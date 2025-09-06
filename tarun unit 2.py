import tkinter as tk
from tkinter import ttk, messagebox, filedialog
from dataclasses import dataclass, field
import time
import csv
import uuid
import json
import os

# ------------------ Binary Heap (Min-Heap) with Index Map ------------------
@dataclass(order=True)
class HeapItem:
    # The tuple 'sort_index' controls ordering in the heap (priority, due_ts, seq)
    sort_index: tuple = field(init=False, repr=False)
    priority: int
    due_ts: float  # epoch seconds when task is due (smaller = sooner)
    seq: int       # tiebreaker that preserves insertion order
    id: str        # stable identifier
    description: str
    category: str
    created_ts: float

    def __post_init__(self):
        self.sort_index = (self.priority, self.due_ts, self.seq)

class BinaryHeap:
    """A proper binary min-heap with O(log n) decrease/increase-key via index map."""
    def __init__(self):
        self._a: list[HeapItem] = []
        self._pos: dict[str, int] = {}  # id -> index

    # --------- Core APIs ---------
    def push(self, item: HeapItem):
        self._a.append(item)
        idx = len(self._a) - 1
        self._pos[item.id] = idx
        self._sift_up(idx)

    def peek(self) -> HeapItem | None:
        return self._a[0] if self._a else None

    def pop(self) -> HeapItem | None:
        if not self._a:
            return None
        self._swap(0, len(self._a) - 1)
        item = self._a.pop()
        self._pos.pop(item.id, None)
        if self._a:
            self._sift_down(0)
        return item

    def update_priority(self, task_id: str, new_priority: int, new_due_ts: float | None = None):
        if task_id not in self._pos:
            return False
        idx = self._pos[task_id]
        item = self._a[idx]
        # update fields
        item.priority = new_priority
        if new_due_ts is not None:
            item.due_ts = new_due_ts
        item.__post_init__()  # recompute sort_index
        # Fix heap by sifting both ways (safe + still O(log n))
        self._sift_up(idx)
        self._sift_down(idx)
        return True

    def remove(self, task_id: str):
        if task_id not in self._pos:
            return None
        idx = self._pos[task_id]
        self._swap(idx, len(self._a) - 1)
        item = self._a.pop()
        self._pos.pop(item.id, None)
        if idx < len(self._a):
            self._sift_up(idx)
            self._sift_down(idx)
        return item

    def __len__(self):
        return len(self._a)

    def items(self):
        return list(self._a)

    # --------- Heap internals ---------
    def _swap(self, i, j):
        self._a[i], self._a[j] = self._a[j], self._a[i]
        self._pos[self._a[i].id] = i
        self._pos[self._a[j].id] = j

    def _sift_up(self, idx):
        while idx > 0:
            parent = (idx - 1) // 2
            if self._a[idx] < self._a[parent]:
                self._swap(idx, parent)
                idx = parent
            else:
                break

    def _sift_down(self, idx):
        n = len(self._a)
        while True:
            left = 2 * idx + 1
            right = left + 1
            smallest = idx
            if left < n and self._a[left] < self._a[smallest]:
                smallest = left
            if right < n and self._a[right] < self._a[smallest]:
                smallest = right
            if smallest != idx:
                self._swap(idx, smallest)
                idx = smallest
            else:
                break

# ------------------ Airport Task Manager ------------------
class AirportTaskManager:
    PRIORITY_LABELS = {
        1: "Emergency",
        2: "High",
        3: "Medium",
        4: "Low",
    }

    def __init__(self):
        self.heap = BinaryHeap()
        self.seq_counter = 0
        self.executed_log: list[HeapItem] = []

    def _next_seq(self):
        self.seq_counter += 1
        return self.seq_counter

    def add_task(self, description: str, priority: int, category: str, due_minutes: int | None):
        now = time.time()
        due_ts = now + (due_minutes * 60) if due_minutes is not None else now + 365*24*3600  # far future if none
        item = HeapItem(priority=priority,
                        due_ts=due_ts,
                        seq=self._next_seq(),
                        id=str(uuid.uuid4())[:8],
                        description=description,
                        category=category,
                        created_ts=now)
        self.heap.push(item)
        return item

    def execute_next(self):
        item = self.heap.pop()
        if item:
            self.executed_log.append(item)
        return item

    def update_task_priority(self, task_id: str, new_priority: int):
        return self.heap.update_priority(task_id, new_priority)

    def cancel_task(self, task_id: str):
        return self.heap.remove(task_id)

    def all_tasks_sorted(self):
        # Return a sorted snapshot (by heap order) without mutating the heap
        return sorted(self.heap.items())

    # ---- Persistence ----
    def to_dicts(self):
        return [vars(i) | {"sort_index": None} for i in self.all_tasks_sorted()]

    def load_from_dicts(self, rows):
        self.heap = BinaryHeap()
        self.seq_counter = 0
        for r in rows:
            item = HeapItem(priority=int(r["priority"]),
                            due_ts=float(r["due_ts"]),
                            seq=int(r["seq"]),
                            id=r["id"],
                            description=r["description"],
                            category=r["category"],
                            created_ts=float(r["created_ts"]))
            self.heap.push(item)
            self.seq_counter = max(self.seq_counter, item.seq)

# ------------------ GUI ------------------
class AirportGUI:
    SAVE_PATH = os.path.join(os.path.expanduser("~"), ".airport_task_queue.json")

    def __init__(self, root):
        self.root = root
        self.root.title("Airport Task Manager — Binary Heap Priority Queue")
        self.root.geometry("1100x720")

        # Theme
        self.style = ttk.Style()
        try:
            if "clam" in self.style.theme_names():
                self.style.theme_use("clam")
        except Exception:
            pass

        self.manager = AirportTaskManager()
        self._auto_exec_on = False
        self._auto_exec_ms = 1500
        self.sort_by = ("priority", False)  # (column, reverse?)

        self._build_menu()
        self._build_top_form()
        self._build_tables()
        self._build_actions()
        self._build_statusbar()
        self._bind_keys()
        self._context_menu()

        self._load_state()
        self._tick()  # start UI refresh timer
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

    # ---- UI builders ----
    def _build_menu(self):
        menubar = tk.Menu(self.root)
        fmenu = tk.Menu(menubar, tearoff=0)
        fmenu.add_command(label="New", accelerator="Ctrl+N", command=lambda: self._on_add(prefill=True))
        fmenu.add_command(label="Import CSV…", accelerator="Ctrl+I", command=self._on_import)
        fmenu.add_command(label="Export CSV…", accelerator="Ctrl+E", command=self._on_export)
        fmenu.add_separator()
        fmenu.add_command(label="Quit", accelerator="Ctrl+Q", command=self._on_close)
        menubar.add_cascade(label="File", menu=fmenu)

        vmenu = tk.Menu(menubar, tearoff=0)
        vmenu.add_command(label="Light/Dark toggle", command=self._toggle_theme)
        vmenu.add_checkbutton(label="Auto Execute", command=self._toggle_auto_execute)
        menubar.add_cascade(label="View", menu=vmenu)

        self.root.config(menu=menubar)

    def _build_top_form(self):
        frm = ttk.LabelFrame(self.root, text="Create Task")
        frm.pack(fill="x", padx=10, pady=10)

        ttk.Label(frm, text="Description").grid(row=0, column=0, padx=8, pady=8, sticky="w")
        self.desc_var = tk.StringVar()
        ttk.Entry(frm, textvariable=self.desc_var, width=48).grid(row=0, column=1, padx=8, pady=8, sticky="w")

        ttk.Label(frm, text="Category").grid(row=0, column=2, padx=8, pady=8)
        self.cat_var = tk.StringVar(value="Operations")
        ttk.Combobox(frm, textvariable=self.cat_var, values=["Operations","Security","Baggage","ATC","Maintenance","VIP"], width=18, state="readonly").grid(row=0, column=3, padx=8, pady=8)

        ttk.Label(frm, text="Priority").grid(row=1, column=0, padx=8, pady=8, sticky="w")
        self.pri_combo = ttk.Combobox(frm, state="readonly", width=18,
                                      values=["1 — Emergency","2 — High","3 — Medium","4 — Low"])
        self.pri_combo.current(1)  # default High
        self.pri_combo.grid(row=1, column=1, padx=8, pady=8, sticky="w")

        ttk.Label(frm, text="Due in (minutes)").grid(row=1, column=2, padx=8, pady=8)
        self.due_var = tk.StringVar()
        ttk.Entry(frm, textvariable=self.due_var, width=10).grid(row=1, column=3, padx=8, pady=8, sticky="w")

        ttk.Button(frm, text="Add Task", command=self._on_add).grid(row=0, column=4, rowspan=2, padx=12, pady=8, sticky="nswe")
        frm.grid_columnconfigure(4, weight=1)

    def _build_tables(self):
        paned = ttk.Panedwindow(self.root, orient=tk.HORIZONTAL)
        paned.pack(fill="both", expand=True, padx=10, pady=5)

        # --- Queue Table ---
        left_frame = ttk.Labelframe(paned, text="Pending Queue (min-heap order)")
        columns = ("id","desc","priority","label","category","created","due")
        self.queue_tv = ttk.Treeview(left_frame, columns=columns, show="headings", height=18)
        self._init_columns(self.queue_tv, columns, (90, 300, 80, 140, 140, 160, 180))
        self.queue_tv.pack(fill="both", expand=True, padx=6, pady=6)

        # style tags
        self.queue_tv.tag_configure("pri1", background="#ffebee")
        self.queue_tv.tag_configure("pri2", background="#fff3e0")
        self.queue_tv.tag_configure("pri3", background="#e3f2fd")
        self.queue_tv.tag_configure("pri4", background="#e8f5e9")
        self.queue_tv.bind("<Double-1>", self._on_double_click)

        # --- Log Table ---
        right_frame = ttk.Labelframe(paned, text="Execution Log")
        log_cols = ("id","desc","priority","label","category","executed","delay(min)")
        self.log_tv = ttk.Treeview(right_frame, columns=log_cols, show="headings", height=18)
        self._init_columns(self.log_tv, log_cols, (90, 320, 80, 140, 140, 180, 120))
        self.log_tv.pack(fill="both", expand=True, padx=6, pady=6)

        paned.add(left_frame, weight=3)
        paned.add(right_frame, weight=2)

    def _build_actions(self):
        bar = ttk.Frame(self.root)
        bar.pack(fill="x", padx=10, pady=6)

        ttk.Button(bar, text="Execute Next (Enter)", command=self._on_execute).pack(side="left", padx=4)
        ttk.Button(bar, text="Execute Until Empty", command=self._on_execute_all).pack(side="left", padx=4)
        ttk.Button(bar, text="Update Priority", command=self._on_update_priority).pack(side="left", padx=4)
        ttk.Button(bar, text="Cancel Task (Del)", command=self._on_cancel).pack(side="left", padx=4)
        ttk.Button(bar, text="Export CSV (Ctrl+E)", command=self._on_export).pack(side="left", padx=16)
        ttk.Button(bar, text="Import CSV (Ctrl+I)", command=self._on_import).pack(side="left", padx=4)
        ttk.Button(bar, text="Clear All", command=self._on_clear_all).pack(side="left", padx=16)

        ttk.Label(bar, text="Search (Ctrl+F)").pack(side="left", padx=(20,4))
        self.search_var = tk.StringVar()
        e = ttk.Entry(bar, textvariable=self.search_var, width=28)
        e.pack(side="left")
        e.bind("<KeyRelease>", lambda evt: self._refresh_tables())

    def _build_statusbar(self):
        self.status = ttk.Label(self.root, anchor="w")
        self.status.pack(fill="x", padx=10, pady=(0,8))

    def _init_columns(self, tv, columns, widths):
        for col, w in zip(columns, widths):
            tv.heading(col, text=col.upper(), command=lambda c=col: self._on_sort(c))
            tv.column(col, width=w, anchor="w")

    def _bind_keys(self):
        self.root.bind("<Control-n>", lambda e: self._on_add(prefill=True))
        self.root.bind("<Control-e>", lambda e: self._on_export())
        self.root.bind("<Control-i>", lambda e: self._on_import())
        self.root.bind("<Control-f>", lambda e: self._focus_search())
        self.root.bind("<Return>", lambda e: self._on_execute())
        self.root.bind("<Delete>", lambda e: self._on_cancel())
        self.root.bind("<Control-q>", lambda e: self._on_close())

    def _context_menu(self):
        self.menu = tk.Menu(self.root, tearoff=0)
        self.menu.add_command(label="Execute Next", command=self._on_execute)
        self.menu.add_command(label="Update Priority", command=self._on_update_priority)
        self.menu.add_command(label="Cancel Task", command=self._on_cancel)
        self.queue_tv.bind("<Button-3>", self._show_context)

    # ---- Actions ----
    def _on_add(self, prefill=False):
        if prefill and not self.desc_var.get():
            self.desc_var.set("New Task")
        desc = self.desc_var.get().strip()
        if not desc:
            messagebox.showwarning("Missing description", "Please enter a task description.")
            return
        cat = self.cat_var.get()
        pri_str = self.pri_combo.get()
        try:
            priority = int(pri_str.split("—")[0].strip())
        except Exception:
            messagebox.showerror("Priority required", "Select a valid priority.")
            return
        due_minutes = None
        if self.due_var.get().strip():
            try:
                due_minutes = max(0, int(self.due_var.get().strip()))
            except ValueError:
                messagebox.showerror("Invalid due", "Enter an integer for 'Due in minutes'.")
                return
        item = self.manager.add_task(desc, priority, cat, due_minutes)
        self.desc_var.set("")
        self.due_var.set("")
        self._refresh_tables()
        self._update_status(f"Added: {item.description} (P{item.priority})")

    def _on_execute(self):
        item = self.manager.execute_next()
        if not item:
            messagebox.showinfo("Queue empty", "No pending tasks.")
            self._auto_exec_on = False
            return
        now = time.time()
        delay_min = max(0.0, (now - item.due_ts) / 60.0)
        self.log_tv.insert("", tk.END, values=(item.id, item.description, item.priority,
                                                AirportTaskManager.PRIORITY_LABELS[item.priority],
                                                item.category, self._ts(now), f"{delay_min:.1f}"))
        # Beep if overdue
        if now > item.due_ts:
            try:
                self.root.bell()
            except Exception:
                pass
        self._refresh_tables()
        self._update_status(f"Executed: {item.description} (P{item.priority})")

    def _on_execute_all(self):
        # run until empty with 0.5s delay between
        def loop():
            if len(self.manager.heap) == 0:
                return
            self._on_execute()
            self.root.after(500, loop)
        loop()

    def _on_update_priority(self):
        sel = self.queue_tv.selection()
        if not sel:
            messagebox.showinfo("Select a task", "Choose a task in the queue to update.")
            return
        iid = sel[0]
        task_id = self.queue_tv.set(iid, "id")
        new_p = tk.simpledialog.askinteger("Update Priority", "Enter new priority (1-4):", minvalue=1, maxvalue=4)
        if new_p is None:
            return
        if self.manager.update_task_priority(task_id, new_p):
            self._refresh_tables()
            self._update_status(f"Priority updated to {new_p} for task {task_id}")
        else:
            messagebox.showerror("Not found", "Task not found (it may have been executed).")

    def _on_cancel(self):
        sel = self.queue_tv.selection()
        if not sel:
            messagebox.showinfo("Select a task", "Choose a task in the queue to cancel.")
            return
        iid = sel[0]
        task_id = self.queue_tv.set(iid, "id")
        item = self.manager.cancel_task(task_id)
        if item:
            self._refresh_tables()
            self._update_status(f"Canceled: {item.description}")
        else:
            messagebox.showerror("Not found", "Task not found.")

    def _on_export(self):
        path = filedialog.asksaveasfilename(title="Export pending queue to CSV", defaultextension=".csv",
                                            filetypes=[("CSV files", "*.csv")])
        if not path:
            return
        cols = ["id","description","priority","label","category","created","due"]
        with open(path, "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(cols)
            for it in self.manager.all_tasks_sorted():
                w.writerow([
                    it.id, it.description, it.priority,
                    AirportTaskManager.PRIORITY_LABELS[it.priority], it.category,
                    self._ts(it.created_ts), self._ts(it.due_ts)
                ])
        self._update_status(f"Exported {len(self.manager.heap)} tasks to CSV")

    def _on_import(self):
        path = filedialog.askopenfilename(title="Import tasks from CSV",
                                          filetypes=[("CSV files", "*.csv")])
        if not path:
            return
        try:
            with open(path, newline="", encoding="utf-8") as f:
                r = csv.DictReader(f)
                for row in r:
                    desc = row.get("description") or row.get("DESC") or row.get("Description")
                    if not desc:
                        continue
                    cat = row.get("category") or row.get("Category") or "Operations"
                    try:
                        pr = int(row.get("priority") or row.get("Priority") or 3)
                    except Exception:
                        pr = 3
                    due_str = row.get("due") or row.get("Due")
                    due_minutes = None
                    if due_str and str(due_str).isdigit():
                        due_minutes = int(due_str)
                    self.manager.add_task(desc, pr, cat, due_minutes)
            self._refresh_tables()
            self._update_status("Imported tasks from CSV")
        except Exception as e:
            messagebox.showerror("Import failed", str(e))

    def _on_clear_all(self):
        # Recreate manager
        self.manager = AirportTaskManager()
        # Clear tables
        for tv in (self.queue_tv, self.log_tv):
            for i in tv.get_children():
                tv.delete(i)
        self._update_status("Cleared all data")

    # ---- Helpers ----
    def _refresh_tables(self):
        query = self.search_var.get().strip().lower()

        # Refresh queue table
        for iid in self.queue_tv.get_children():
            self.queue_tv.delete(iid)
        items = self.manager.all_tasks_sorted()

        # Sorting for user-selected column (client-side)
        col, reverse = self.sort_by
        items.sort(key=lambda it: self._sort_key(it, col), reverse=reverse)

        now = time.time()
        for it in items:
            if query and (query not in it.description.lower() and query not in it.category.lower() and query not in it.id.lower()):
                continue
            tag = f"pri{it.priority}"
            label = AirportTaskManager.PRIORITY_LABELS.get(it.priority, str(it.priority))
            if now > it.due_ts:
                label += "  (OVERDUE)"
            self.queue_tv.insert("", tk.END, values=(it.id, it.description, it.priority, label, it.category,
                                                      self._ts(it.created_ts), self._ts(it.due_ts)), tags=(tag,))

        # Update status
        next_item = self.manager.heap.peek()
        next_label = f"Next: {next_item.description} (P{next_item.priority})" if next_item else "Next: —"
        self.status.config(text=f"Pending: {len(self.manager.heap)}    Executed: {len(self.manager.executed_log)}    {next_label}")

    def _sort_key(self, it: HeapItem, col: str):
        return {
            "id": it.id,
            "desc": it.description.lower(),
            "priority": it.priority,
            "label": (it.priority, it.due_ts, it.seq),
            "category": it.category.lower(),
            "created": it.created_ts,
            "due": it.due_ts,
        }[col]

    def _ts(self, ts: float) -> str:
        return time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(ts))

    def _update_status(self, msg: str):
        self.status.config(text=f"{self.status.cget('text')}    |    {msg}")

    def _tick(self):
        # periodic UI update (overdue highlighting, optional auto-execute)
        self._refresh_tables()
        if self._auto_exec_on and len(self.manager.heap) > 0:
            self._on_execute()
            # keep toggled on if more remain
            if len(self.manager.heap) == 0:
                self._auto_exec_on = False
        self.root.after(1200, self._tick)

    def _on_sort(self, column):
        col, rev = self.sort_by
        if column == col:
            self.sort_by = (column, not rev)
        else:
            self.sort_by = (column, False)
        self._refresh_tables()

    def _show_context(self, event):
        try:
            rowid = self.queue_tv.identify_row(event.y)
            if rowid:
                self.queue_tv.selection_set(rowid)
                self.menu.tk_popup(event.x_root, event.y_root)
        finally:
            self.menu.grab_release()

    def _on_double_click(self, event):
        # quick inline update priority
        sel = self.queue_tv.selection()
        if not sel:
            return
        iid = sel[0]
        task_id = self.queue_tv.set(iid, "id")
        self._on_update_priority()

    def _focus_search(self):
        for child in self.root.winfo_children():
            if isinstance(child, ttk.Frame) or isinstance(child, ttk.LabelFrame):
                for grand in child.winfo_children():
                    if isinstance(grand, ttk.Entry) and grand.cget("width") == 28:
                        grand.focus_set()
                        return

    def _toggle_theme(self):
        # quick light/dark toggle among available themes
        themes = self.style.theme_names()
        cur = self.style.theme_use()
        if "alt" in themes and cur != "alt":
            self.style.theme_use("alt")
        elif "clam" in themes and cur != "clam":
            self.style.theme_use("clam")
        elif "default" in themes and cur != "default":
            self.style.theme_use("default")

    def _toggle_auto_execute(self):
        self._auto_exec_on = not self._auto_exec_on

    # ---- Persistence ----
    def _load_state(self):
        if not os.path.exists(self.SAVE_PATH):
            return
        try:
            with open(self.SAVE_PATH, "r", encoding="utf-8") as f:
                data = json.load(f)
            self.manager.load_from_dicts(data.get("pending", []))
            for row in data.get("executed", []):
                # minimal add to log table for view
                self.log_tv.insert("", tk.END, values=(row["id"], row["description"], row["priority"],
                                                         AirportTaskManager.PRIORITY_LABELS.get(int(row["priority"]), str(row["priority"])),
                                                         row.get("category",""), row.get("executed",""), row.get("delay(min)","")))
        except Exception:
            pass

    def _save_state(self):
        try:
            data = {
                "pending": self.manager.to_dicts(),
                "executed": []
            }
            # capture a light version of log table
            for iid in self.log_tv.get_children():
                vals = self.log_tv.item(iid, "values")
                keys = ("id","description","priority","label","category","executed","delay(min)")
                data["executed"].append({k:v for k,v in zip(keys, vals)})
            with open(self.SAVE_PATH, "w", encoding="utf-8") as f:
                json.dump(data, f, indent=2)
        except Exception:
            pass

    def _on_close(self):
        self._save_state()
        self.root.destroy()


# ------------------ Run App ------------------
if __name__ == "__main__":
    root = tk.Tk()
    app = AirportGUI(root)
    root.mainloop()
