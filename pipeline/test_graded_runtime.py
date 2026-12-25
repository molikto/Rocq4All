"""End-to-end tests for raw usage checking via the extracted direct checker."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def binder(tag, domain, body, grade):
    fields = {"binderInfo": "default", "type": domain, "body": body, "name": 0}
    if grade is not None:
        fields["mult"] = grade
    return {tag: fields}


def example(grade, *, use=True, global_grade=None, follow=None,
            axiom=False, declared=None):
    # Type 0, x, and (x -> x) under x : Type 0. Reusing x directly
    # demands runtime access. Occurrences in the product are static.
    rows = [
        {"meta": {"exporter": {"name": "rocq4all-export", "version": "1.0.0"},
                  "format": {"dialect": {"name": "rocq4all", "version": "2"},
                             "version": "3.1.0"}, "rocq": {"version": "9.4"}}},
        {"univs": {"cstrs": [], "levels": [0]}},
        {"retro": dict.fromkeys(["array", "eq", "float", "int", "quot", "quotMk", "string"])},
        {"in": 1, "str": {"pre": 0, "str": "Usage"}},
        {"in": 2, "num": {"i": 0, "pre": 1}},
        {"in": 3, "str": {"pre": 2, "str": "first"}},
        {"il": 1, "succ": 0},
    ]
    def term(payload):
        index = term.next
        term.next += 1
        rows.append({"ie": index, **payload})
        return index
    term.next = 0
    universe = term({"sort": 1})
    x = term({"bvar": 0})
    arrow = term(binder("forallE", x, term({"bvar": 1}), None))
    value = x if use else arrow
    body = term(binder("lam", universe, value, grade))
    typ = term(binder("forallE", universe, universe, declared or grade))
    const = {"name": 3, "type": typ, "body": None if axiom else body, "univs": "mono"}
    if global_grade:
        const["mult"] = global_grade
    rows.append({"rconst": const})
    if follow:
        rows.append({"in": 4, "str": {"pre": 2, "str": "entry"}})
        if follow == "reference":
            final = term({"const": {"name": 3, "us": []}})
        else:
            final = term(binder("lam", universe, arrow, grade))
        rows.append({"rconst": {"name": 4, "type": typ, "body": final, "univs": "mono"}})
    return rows


def main(checker):
    with tempfile.TemporaryDirectory(prefix="graded-") as work:
        path = Path(work) / "input.ndjson"

        def check(rows, expected, *options):
            path.write_text("".join(json.dumps(row) + "\n" for row in rows))
            proc = subprocess.run([checker, *options, path], capture_output=True, timeout=30)
            code = {"ACCEPT": 0, "REJECT": 1, "PARSE ERROR": 2, "DECLINED": 2}[expected]
            assert (proc.returncode, proc.stdout.strip()) == (code, expected.encode()), (
                expected, options, rows, proc.stdout, proc.stderr)
            check.count += 1
        check.count = 0
        zero = example("zero")
        check(zero, "ACCEPT")
        check(zero, "REJECT", "--runtime")
        check(example(None), "ACCEPT", "--runtime")
        check(example("many"), "ACCEPT", "--prop", "--runtime")
        check(example("zero", use=False), "ACCEPT", "--runtime", "--rocq")
        check(example("zero", use=False, declared="many"), "REJECT", "--runtime")
        fixtures = Path(__file__).resolve().parent / "fixtures" / "qtt"
        for name, expected in (("erased_argument", "ACCEPT"), ("retained_argument", "REJECT")):
            data = (fixtures / (name + ".ndjson")).read_text()
            rows = [json.loads(line) for line in data.splitlines()]
            check(rows, "ACCEPT")
            check(rows, expected, "--runtime")
        check(example("zero", follow="independent"), "REJECT", "--runtime")
        check(example("zero", global_grade="zero"), "REJECT", "--runtime")
        check(example("zero", global_grade="zero", follow="independent"), "ACCEPT", "--runtime")
        check(example("zero", global_grade="zero", follow="reference"), "REJECT", "--runtime")
        check(example(None, follow="reference"), "ACCEPT", "--runtime")
        check(example(None, axiom=True), "REJECT", "--runtime")
        check(example(None, axiom=True, follow="reference"), "REJECT", "--runtime")
        check(example("unknown"), "PARSE ERROR", "--runtime")
        check(zero[:3], "DECLINED", "--runtime")
        for conflict in ("--incremental", "--lean", "--template-first", "--reprint"):
            proc = subprocess.run([checker, "--runtime", conflict, path], capture_output=True, timeout=30)
            assert proc.returncode == 3, conflict
        print(f"PASS graded runtime ({check.count} exports and 4 conflicting options)")


if __name__ == "__main__":
    main(sys.argv[1])
