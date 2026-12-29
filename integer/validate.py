"""Check the export's theorem names and the complete list of axioms it uses."""
import json
from pathlib import Path
import sys

allowed = {("propext",), ("Classical", "choice"), ("Quot", "sound")}
targets = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
required = {"IntegerRoots.comparison", "IntegerRoots.integer_quotient_of_first_visits",
            "IntegerRoots.source_count_limit", "PairForest.retained_bound", "PairForest.pair_cut"}
required.update({"IntegerRoots.integer_ratio_limit", "IntegerRoots.integer_limits",
                 "IntegerRoots.integer_trace_variation","IntegerRoots.Gap.Mix.rstation_five",
                 "IntegerRoots.Gap.Floor.digit_density_floor","IntegerRoots.ratio_at_one"})
required.update({"IntegerRoots.Gap.Uniform."+t for t in (
    "bounded_iff","bounded_iff_pair","bounded_iff_watch","bounded_iff_watch_exit",
    "bounded_iff_candidate3","off_candidate3","off_candidate",
    "bounded_iff_integer_octaves","escaped_interval",
    "count_starts","bounded_iff_candidate","watch_sparse","uniform_error","ceiling_error","escape_witness")})
required.update({
    "IntegerRoots.Gap.Uniform.mem_starts_record",
    "IntegerRoots.Gap.Uniform.starts_self",
    "IntegerRoots.Gap.Uniform.starts_nested",
    "IntegerRoots.Gap.Uniform.starts_meet",
    "IntegerRoots.Gap.Uniform.maxRoots_range",
    "IntegerRoots.Gap.Uniform.maxRoots_disjoint",
    "IntegerRoots.Gap.Uniform.maxRoots_cover",
    "IntegerRoots.Gap.Uniform.maximal_packing",
    "IntegerRoots.Gap.Uniform.escape_maximal",
    "IntegerRoots.Gap.Uniform.bounded_iff_maximal",
    "IntegerRoots.Gap.Uniform.deep_subset_max",
    "IntegerRoots.Gap.Uniform.pairCount_small",
    "IntegerRoots.Gap.Uniform.bounded_iff_pair_dips_on",
    "IntegerRoots.Gap.Uniform.bounded_iff_maximal_pairs",
    "IntegerRoots.Gap.Uniform.bounded_iff_deep_pairs",
    "IntegerRoots.Gap.Uniform.mem_commonPairs",
    "IntegerRoots.Gap.Uniform.commonPairs_maximal",
    "IntegerRoots.Gap.Uniform.commonPairs_card",
    "IntegerRoots.Gap.Uniform.bounded_iff_commonPairs",
    "IntegerRoots.Gap.Uniform.bounded_iff_pair_limit_on",
    "IntegerRoots.Gap.Uniform.bounded_iff_commonPairs_limit",
    "IntegerRoots.Gap.Uniform.bounded_iff_deep_pairs_limit",
    "IntegerRoots.Gap.Uniform.pick_interval",
    "IntegerRoots.Gap.Uniform.eligible_from",
    "IntegerRoots.Gap.Uniform.pick_exists",
    "IntegerRoots.Gap.Uniform.pick_le",
    "IntegerRoots.Gap.Uniform.pick_spec",
    "IntegerRoots.Gap.Uniform.eligible_eventually",
    "IntegerRoots.Gap.Uniform.eligible_escapes",
    "IntegerRoots.Gap.Uniform.pick_stabilizes",
    "IntegerRoots.Gap.Uniform.all_record_mass",
    "IntegerRoots.Gap.Uniform.escape_selected",
    "IntegerRoots.Gap.Uniform.bounded_iff_pick",
    "IntegerRoots.Gap.Uniform.bounded_iff_pick_integer",
    "IntegerRoots.OrbitAudit.skip",
    "IntegerRoots.OrbitAudit.shortcut_subsequence",
    "IntegerRoots.OrbitAudit.ordinary_covered",
    "IntegerRoots.OrbitAudit.same_boundedness",
    "IntegerRoots.OrbitAudit.p_eq",
    "IntegerRoots.OrbitAudit.visits_iff",
    "IntegerRoots.OrbitAudit.literal_count",
    "IntegerRoots.OrbitAudit.ordinary_iff_mass",
    "IntegerRoots.OrbitAudit.ordinary_iff_exit",
    "IntegerRoots.OrbitAudit.ordinary_iff_one_tree",
    "IntegerRoots.OrbitAudit.ordinary_iff_pairs",
    "IntegerRoots.PositiveGapAudit.encoded",
    "IntegerRoots.PositiveGapAudit.encoded_length",
    "IntegerRoots.PositiveGapAudit.encoded_gaps",
    "IntegerRoots.PositiveGapAudit.encoded_prob",
    "IntegerRoots.PositiveGapAudit.encoded_X",
    "IntegerRoots.PositiveGapAudit.encoded_legal",
    "IntegerRoots.PositiveGapAudit.encoded_height",
    "IntegerRoots.PositiveGapAudit.H_append",
    "IntegerRoots.PositiveGapAudit.encoded_append",
    "IntegerRoots.PositiveGapAudit.encoded_accepted",
    "IntegerRoots.PositiveGapAudit.encoded_exit",
    "IntegerRoots.PositiveGapAudit.digit_hasSum",
    "IntegerRoots.PositiveGapAudit.exit_hasSum",
    "IntegerRoots.PositiveGapAudit.count_hasSum",
})
if len(targets) != 291 or len(targets) != len(set(targets)) or not required.issubset(targets):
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
