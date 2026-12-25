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


def universe_argument(grade, *, lower=False, use_let=False):
    """Pass a type variable between distinct universes in a retained slot."""
    rows = example(grade)[:7]
    rows.extend([{"il": 2, "succ": 1}, {"ie": 0, "sort": 1}, {"ie": 1, "sort": 2},
                 {"ie": 2, "bvar": 0}])
    source, target = (1, 0) if lower else (0, 1)
    if use_let:
        rows.append({"ie": 3, "letE": {"name": 0, "type": target, "value": 2,
                                      "body": 2, "nondep": False}})
    else:
        rows.append({"ie": 3, **binder("lam", target, 2, "many")})
        rows.append({"ie": 4, "app": {"fn": 3, "arg": 2}})
    index = rows[-1]["ie"] + 1
    rows.extend([{"ie": index, **binder("lam", source, index - 1, grade)},
                 {"ie": index + 1, **binder("forallE", source, target, grade)},
                 {"rconst": {"name": 3, "type": index + 1, "body": index, "univs": "mono"}}])
    return rows


def with_field_grade(path, field_grade):
    """Update both the constructor field and its corresponding product."""
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    by_id = {row["ie"]: row for row in rows if "ie" in row}
    block = next(row["rinductive"] for row in rows if "rinductive" in row)
    ctor = block["bodies"][0]["ctors"][1]
    ctor["args"][0]["mult"] = field_grade
    by_id[ctor["type"]]["forallE"]["mult"] = field_grade
    return rows


def field_example(fixtures, field_grade, parameter_grade):
    rows = with_field_grade(fixtures / "erased_field.ndjson", field_grade)
    entry = rows[-1]["rconst"]
    by_id = {row["ie"]: row for row in rows if "ie" in row}
    by_id[entry["type"]]["forallE"]["mult"] = parameter_grade
    by_id[entry["body"]]["lam"]["mult"] = parameter_grade
    return rows


def case_example(fixtures, field="many", scrutinee="many"):
    """pred : nat -> nat, with independent grades for S's field and the scrutinee."""
    rows = field_example(fixtures, field, scrutinee)
    terms = {row["ie"]: row for row in rows if "ie" in row}
    terms[11]["construct"]["cidx"] = 0
    terms[12].pop("app")
    terms[12]["case"] = {
        "ind": {"idx": 0, "name": 4}, "npar": 0, "relevance": "relevant", "scrut": 0,
        "pred": {"invert": [], "names": [{"name": 0}], "params": [], "return": 7, "us": []},
        "branches": [{"body": 11, "names": []},
                     {"body": 0, "names": [{"name": 0, "mult": field}]}],
    }
    return rows, terms[12]["case"]


def projection_example(fixtures, field_grade="many", record_grade="many"):
    """get : (0 A : Type) -> Box A -> A. Field zero has slot one."""
    rows = [json.loads(line) for line in
            (fixtures / "record_projection.ndjson").read_text().splitlines()]
    terms = {row["ie"]: row for row in rows if "ie" in row}
    block = next(row["rinductive"] for row in rows if "rinductive" in row)
    ctor = block["bodies"][0]["ctors"][0]
    ctor["args"][0]["mult"] = field_grade
    telescope = terms[ctor["type"]]["forallE"]
    terms[telescope["body"]]["forallE"]["mult"] = field_grade
    entry = rows[-1]["rconst"]
    for key, tag in (("type", "forallE"), ("body", "lam")):
        inner = terms[entry[key]][tag]["body"]
        terms[inner][tag]["mult"] = record_grade
    return rows


def main(checker, corpus=None):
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
        for use_let in (False, True):
            raised = universe_argument("many", use_let=use_let)
            check(raised, "ACCEPT")
            check(raised, "ACCEPT", "--runtime")
            check(universe_argument("many", use_let=use_let, lower=True), "REJECT", "--runtime")
            erased = universe_argument("zero", use_let=use_let)
            check(erased, "ACCEPT")
            check(erased, "REJECT", "--runtime")
        fixtures = Path(__file__).resolve().parent / "fixtures" / "qtt"
        for name, expected in (("erased_argument", "ACCEPT"), ("retained_argument", "REJECT")):
            data = (fixtures / (name + ".ndjson")).read_text()
            rows = [json.loads(line) for line in data.splitlines()]
            check(rows, "ACCEPT")
            check(rows, expected, "--runtime")
        for field in ("zero", "many"):
            for parameter in ("zero", "many"):
                data = field_example(fixtures, field, parameter)
                check(data, "ACCEPT")
                forbidden = field == "many" and parameter == "zero"
                check(data, "REJECT" if forbidden else "ACCEPT", "--runtime")

        data = field_example(fixtures, "zero", "zero")
        # An ordinary nullary constructor does not need the erased variable.
        ctor = next(row["construct"] for row in data if "construct" in row)
        ctor["cidx"] = 0
        lam = next(row["lam"] for row in data if "lam" in row)
        lam["body"] = next(row["ie"] for row in data if "construct" in row)
        check(data, "ACCEPT", "--runtime")
        ctor["cidx"] = 1
        check(data, "REJECT", "--runtime")  # missing field
        ctor["cidx"] = 2
        check(data, "REJECT", "--runtime")  # unknown constructor
        ctor["cidx"] = 0
        lam["body"] = next(row["ie"] for row in data if "app" in row)
        check(data, "REJECT", "--runtime")  # extra field

        data = field_example(fixtures, "zero", "zero")
        block = next(row["rinductive"] for row in data if "rinductive" in row)
        block["bodies"][0]["ctors"][1]["args"][0]["mult"] = "many"
        check(data, "REJECT", "--runtime")  # field and constructor type disagree

        # A closed data entry can put an axiom in an erased field.
        # Its retained twin must fail even though both have the same type.
        for grade, outcome in (("zero", "ACCEPT"), ("many", "REJECT")):
            data = with_field_grade(fixtures / "erased_axiom.ndjson", grade)
            check(data, "ACCEPT")
            check(data, outcome, "--runtime")

        # A static axiom can inhabit an empty data type. No runtime
        # program may return that axiom. The empty declaration itself is
        # valid, as witnessed by the independent identity entry below.
        data = with_field_grade(fixtures / "erased_axiom.ndjson", "zero")
        member = next(row["rinductive"]["bodies"][0] for row in data if "rinductive" in row)
        member["ctors"] = []
        data = [row for row in data if row.get("ie") not in (9, 10)]
        entry = data.pop()["rconst"]
        entry["body"] = 8
        check(data + [{"rconst": entry}], "ACCEPT")
        check(data + [{"rconst": entry}], "REJECT", "--runtime")
        identity = data + [{"ie": 9, **binder("forallE", 7, 7, None)},
                           {"ie": 10, **binder("lam", 7, 0, None)},
                           {"rconst": {**entry, "type": 9, "body": 10}}]
        check(identity, "ACCEPT", "--runtime")

        # pack : (0 A : Type) -> A -> Box A. The second argument's
        # type depends on the first even though the first is erased.
        data = [json.loads(line) for line in
                (fixtures / "dependent_box.ndjson").read_text().splitlines()]
        check(data, "ACCEPT")
        check(data, "ACCEPT", "--runtime")
        block = next(row["rinductive"] for row in data if "rinductive" in row)
        member = block["bodies"][0]
        by_id = {row["ie"]: row for row in data if "ie" in row}
        block["params"][0]["mult"] = "many"
        for index in (member["type"], member["ctors"][0]["type"]):
            by_id[index]["forallE"]["mult"] = "many"
        check(data, "ACCEPT")
        check(data, "REJECT", "--runtime")

        for field in ("zero", "many"):
            for scrutinee in ("zero", "many"):
                data, case = case_example(fixtures, field, scrutinee)
                check(data, "ACCEPT")
                retained = field == scrutinee == "many"
                check(data, "ACCEPT" if retained else "REJECT", "--runtime")
        data, case = case_example(fixtures, "zero")
        case["scrut"] = 11  # O, so the offending S branch is unreachable.
        check(data, "ACCEPT")
        check(data, "REJECT", "--runtime")
        case["branches"][1]["body"] = 11
        check(data, "ACCEPT", "--runtime")
        case["branches"][1]["names"][0]["mult"] = "many"
        check(data, "REJECT", "--runtime")
        data, case = case_example(fixtures)
        case["pred"]["invert"] = [0]
        check(data, "REJECT", "--runtime")
        case["pred"]["invert"] = []
        case["branches"].pop()
        check(data, "REJECT", "--runtime")

        # A dependent eliminator and a separate data entry that copies S O.
        data = [json.loads(line) for line in
                (fixtures / "nat_eliminator.ndjson").read_text().splitlines()]
        check(data, "ACCEPT")
        check(data, "ACCEPT", "--runtime")
        entry = next(i for i, row in enumerate(data) if "rconst" in row)
        recursor = data[:entry + 1]
        check(recursor, "ACCEPT", "--runtime")
        fix = next(row["fix"] for row in recursor if "fix" in row)
        fix["idx"] = 1
        check(recursor, "REJECT", "--runtime")
        fix["idx"] = 0
        definition = fix["defs"][0]
        definition["rarg"] = 0
        check(recursor, "REJECT", "--runtime")
        definition["rarg"] = 3

        # Replace the base case z : P O by self P z step O. It is still
        # well typed, but recurses on O forever. The ordinary compatibility
        # mode permits this shape. ElimGuard must reject the whole block.
        pos = next(i for i, row in enumerate(recursor) if "case" in row)
        case = recursor[pos]["case"]
        for row in recursor[pos:]:
            if "ie" in row:
                row["ie"] += 4
            if "lam" in row:
                row["lam"]["body"] += 4
        definition["body"] += 4
        recursor[-1]["rconst"]["body"] += 4
        case["branches"][0]["body"] = 36
        recursor[pos:pos] = [
            {"ie": 33, "app": {"fn": 12, "arg": 11}},
            {"ie": 34, "app": {"fn": 33, "arg": 10}},
            {"ie": 35, "app": {"fn": 34, "arg": 3}},
            {"ie": 36, "app": {"fn": 35, "arg": 8}},
        ]
        check(recursor, "ACCEPT")
        check(recursor, "REJECT", "--runtime")

        # Both the selected field and the input record must be retained.
        for field in ("zero", "many"):
            for record in ("zero", "many"):
                data = projection_example(fixtures, field, record)
                check(data, "ACCEPT")
                retained = field == record == "many"
                check(data, "ACCEPT" if retained else "REJECT", "--runtime")
        for key, value in (("npars", 0), ("idx", 1)):
            data = projection_example(fixtures)
            projection = next(row["proj"] for row in data if "proj" in row)
            projection[key] = value
            check(data, "REJECT", "--runtime")

        # An earlier zero-use definition may project in static mode.
        data = projection_example(fixtures, "zero")
        data[-1]["rconst"]["mult"] = "zero"
        # The separate entry returns Type 0, which has type Type 1.
        data.extend([{"in": 6, "str": {"pre": 2, "str": "entry"}},
                     {"il": 2, "succ": 1}, {"ie": 15, "sort": 2},
                     {"rconst": {"name": 6, "type": 15, "body": 0, "univs": "mono"}}])
        check(data, "ACCEPT", "--runtime")
        check(example("zero", follow="independent"), "REJECT", "--runtime")
        check(example("zero", global_grade="zero"), "REJECT", "--runtime")
        check(example("zero", global_grade="zero", follow="independent"), "ACCEPT", "--runtime")
        check(example("zero", global_grade="zero", follow="reference"), "REJECT", "--runtime")
        check(example(None, follow="reference"), "ACCEPT", "--runtime")
        check(example(None, axiom=True), "REJECT", "--runtime")
        check(example(None, axiom=True, follow="reference"), "REJECT", "--runtime")
        check(example("unknown"), "PARSE ERROR", "--runtime")
        check(zero[:3], "DECLINED", "--runtime")
        if corpus is not None:
            # Generated by export_tests.exe. Keep the standalone fixtures
            # runnable even when the full pipeline corpus has not been built.
            for name, mode, expected in (
                ("graded_nat", "--sprop", "ACCEPT"),
                ("fix_shape", "--sprop", "REJECT"),
                ("fix_bad_rarg", "--sprop", "REJECT"),
                ("add", "--sprop", "REJECT"),
                ("native_case_zero", "--sprop", "ACCEPT"),
                ("native_case_succ", "--sprop", "ACCEPT"),
                ("native_case_wrong", "--sprop", "REJECT"),
                ("closed_prop_choice", "--prop", "ACCEPT"),
                ("sort_poly_type_box", "--sprop", "ACCEPT"),
                ("sort_poly_prop_box", "--prop", "ACCEPT"),
                ("sort_poly_sprop_box", "--sprop", "REJECT"),
                ("sort_poly_box_computes", "--prop", "ACCEPT"),
                ("grade_mismatch", "--sprop", "REJECT"),
                ("record_eta", "--sprop", "ACCEPT"),
                ("sort_poly_type_record", "--prop", "ACCEPT"),
                ("sort_poly_prop_record", "--prop", "ACCEPT"),
                ("sort_poly_record_computes", "--prop", "ACCEPT"),
                ("sort_poly_sprop_record", "--sprop", "REJECT"),
            ):
                rows = [json.loads(line) for line in
                        (Path(corpus) / (name + ".ndjson")).read_text().splitlines()]
                check(rows, expected, "--runtime", mode)
                if name in ("sort_poly_sprop_record", "sort_poly_sprop_box"):
                    # The SProp entry is irrelevant. Keep the entire export
                    # as a prefix and give it a separate relevant entry.
                    assert rows[-1]["rconst"]["relevance"] == "irrelevant"
                    def fresh(key):
                        return 1 + max(row.get(key, 0) for row in rows)

                    name, level, term = fresh("in"), fresh("il"), fresh("ie")
                    rows.extend([{"in": name, "num": {"pre": 0, "i": 0}},
                                 {"in": name + 1, "str": {"pre": name, "str": "graded_entry"}},
                                 {"il": level, "succ": 0}, {"il": level + 1, "succ": level},
                                 {"ie": term, "sort": level}, {"ie": term + 1, "sort": level + 1},
                                 {"rconst": {"name": name + 1, "type": term + 1, "body": term,
                                             "univs": "mono"}}])
                    check(rows, "ACCEPT", "--runtime", mode)

            # forget : (0 n : nat) -> nbox n -> nat. The constructor
            # produces nbox O. The inversion index is n, never a runtime
            # read, even though the inductive's index binder is many.
            data = [json.loads(line) for line in
                    (Path(corpus) / "nbox.ndjson").read_text().splitlines()]
            case = {"ind": {"idx": 0, "name": 29}, "npar": 0, "relevance": "relevant",
                    "pred": {"invert": [18], "names": [{"name": 0}, {"name": 0}],
                             "params": [], "return": 11, "us": []},
                    "scrut": 8, "branches": [{"body": 7, "names": []}]}
            data.extend([{"ie": 16, "ind": {"idx": 0, "name": 29, "us": []}},
                         {"ie": 17, "app": {"fn": 16, "arg": 8}},
                         {"ie": 18, "bvar": 1}, {"ie": 19, "case": case},
                         {"ie": 20, **binder("lam", 17, 19, None)},
                         {"ie": 21, **binder("lam", 11, 20, "zero")},
                         {"ie": 22, **binder("forallE", 17, 11, None)},
                         {"ie": 23, **binder("forallE", 11, 22, "zero")},
                         {"in": 30, "str": {"pre": 28, "str": "forget"}},
                         {"rconst": {"name": 30, "type": 23, "body": 21, "univs": "mono"}}])
            check(data, "ACCEPT")
            check(data, "ACCEPT", "--runtime")
            case["branches"][0]["body"] = 18  # Return the same erased index.
            check(data, "ACCEPT")
            check(data, "REJECT", "--runtime")
            case["branches"][0]["body"] = 7
            case["pred"]["invert"] = [7]  # O does not agree with the scrutinee's n.
            check(data, "REJECT", "--runtime")

        for conflict in ("--incremental", "--lean", "--template-first", "--reprint"):
            proc = subprocess.run([checker, "--runtime", conflict, path], capture_output=True, timeout=30)
            assert proc.returncode == 3, conflict
        print(f"PASS graded runtime ({check.count} exports and 4 conflicting options)")


if __name__ == "__main__":
    main(*sys.argv[1:])
