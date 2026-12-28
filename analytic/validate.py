"""Check the export's theorem names and the complete list of axioms it uses."""
import json
from pathlib import Path
import sys

allowed = {("propext",), ("Classical", "choice"), ("Quot", "sound")}
targets = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
required = {"RL.ratio_limit", "RL.almost_sure", "RL.tao_input", "RL.wren_mean",
            "RL.maximal_ratios", "RL.walk_constant_error", "RL.ratio_constant_unique"}
if len(targets) != len(set(targets)) or not required.issubset(targets):
    raise SystemExit("Check targets.txt")
names = {0: ()}
axioms, theorems = set(), set()
with open(sys.argv[2], encoding="utf-8") as file:
    for line in file:
        record = json.loads(line)
        if "in" in record:
            node = record.get("str", record.get("num"))
            part = node["str"] if "str" in node else node["i"]
            names[record["in"]] = names[node["pre"]] + (part,)
        if "axiom" in record:
            axioms.add(names[record["axiom"]["name"]])
        if "thm" in record:
            theorems.add(names[record["thm"]["name"]])
missing = [t for t in targets if tuple(t.split(".")) not in theorems]
if missing:
    raise SystemExit(f"Missing theorem(s) {missing}")
if axioms - allowed:
    raise SystemExit(f"Unexpected axiom(s) {axioms - allowed}")
print("Theorems present", *targets)
print("Axioms", *sorted(".".join(a) for a in axioms))
