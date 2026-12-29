import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# First meetings in finite binary forests

The two children refer to the two incoming branches. Vertices carry
natural number labels. In an exit forest labels are distinct positive
integers. The identities allow any weights in a commutative semiring.
In particular, they apply to counts, positive front weights and signed
sources. The rank estimate is deterministic and uses distinctness.

This module does not assume any analytic estimate for Collatz trajectories.
-/

namespace PairForest

inductive Tree where
  | empty
  | node (v : ℕ) (even odd : Tree)

namespace Tree

def labels : Tree → List ℕ
  | empty => []
  | node v e o => v :: (e.labels ++ o.labels)

/-- A split is labelled by the larger of the two minimum input labels.
A missing branch gives no split. -/
def key (e o : Tree) : Option ℕ :=
  if he : e.labels.toFinset.Nonempty then
    if ho : o.labels.toFinset.Nonempty then
      some (max (e.labels.toFinset.min' he) (o.labels.toFinset.min' ho))
    else none
  else none

/-- All split labels, without any implicit deduplication. -/
def keys : Tree → List ℕ
  | empty => []
  | node _ e o => (key e o).toList ++ e.keys ++ o.keys

/-- Every split label belongs to its subtree and has a strictly smaller
competitor in that subtree. The latter fact prevents reuse downstream. -/
def Valid (xs ks : List ℕ) : Prop :=
  ks.Nodup ∧ ∀ z ∈ ks, z ∈ xs ∧ ∃ w ∈ xs, w < z

lemma valid_append {xs ys as' bs : List ℕ} (h : (xs ++ ys).Nodup)
    (hx : Valid xs as') (hy : Valid ys bs) : Valid (xs ++ ys) (as' ++ bs) := by
  obtain ⟨_, _, hxy⟩ := List.nodup_append.mp h
  refine ⟨List.nodup_append.mpr ⟨hx.1, hy.1, ?_⟩, ?_⟩
  · intro a ha b hb
    exact hxy a (hx.2 a ha).1 b (hy.2 b hb).1
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨h0,w,hw,hwz⟩ := hx.2 z hz
      exact ⟨List.mem_append.mpr (.inl h0), w, List.mem_append.mpr (.inl hw), hwz⟩
    · obtain ⟨h0,w,hw,hwz⟩ := hy.2 z hz
      exact ⟨List.mem_append.mpr (.inr h0), w, List.mem_append.mpr (.inr hw), hwz⟩

lemma valid_cons {xs ks : List ℕ} {v : ℕ} (h : Valid xs ks) : Valid (v :: xs) ks := by
  refine ⟨h.1, ?_⟩
  intro z hz
  obtain ⟨h0,w,hw,hwz⟩ := h.2 z hz
  exact ⟨List.mem_cons_of_mem _ h0,w,List.mem_cons_of_mem _ hw,hwz⟩

lemma min_fresh {xs ks : List ℕ} (h : Valid xs ks)
    (hne : xs.toFinset.Nonempty) : xs.toFinset.min' hne ∉ ks := by
  intro hm
  obtain ⟨_,w,hw,hwz⟩ := h.2 _ hm
  exact (not_lt_of_ge (xs.toFinset.min'_le w (List.mem_toFinset.mpr hw))) hwz

lemma valid_keys (t : Tree) (h : t.labels.Nodup) : Valid t.labels t.keys := by
  induction t with
  | empty => simp [Valid, labels, keys]
  | node v e o ie io =>
    have hn := (List.nodup_cons.mp h).2
    obtain ⟨he,ho,heo⟩ := List.nodup_append.mp hn
    have ve := ie he
    have vo := io ho
    have va := valid_append hn ve vo
    rw [keys, List.append_assoc, labels]
    apply valid_cons
    unfold key
    split
    · rename_i hne
      split
      · rename_i hno
        let a := e.labels.toFinset.min' hne
        let b := o.labels.toFinset.min' hno
        have ha : a ∈ e.labels := List.mem_toFinset.mp (Finset.min'_mem _ _)
        have hb : b ∈ o.labels := List.mem_toFinset.mp (Finset.min'_mem _ _)
        have hab := heo a ha b hb
        change Valid _ (max a b :: (e.keys ++ o.keys))
        refine ⟨List.nodup_cons.mpr ⟨?_, va.1⟩, ?_⟩
        · rcases lt_or_gt_of_ne hab with hlt | hgt
          · rw [max_eq_right hlt.le]
            intro hz
            rcases List.mem_append.mp hz with hz | hz
            · exact heo _ (ve.2 _ hz).1 _ hb rfl
            · exact min_fresh vo hno hz
          · rw [max_eq_left hgt.le]
            intro hz
            rcases List.mem_append.mp hz with hz | hz
            · exact min_fresh ve hne hz
            · exact heo _ ha _ (vo.2 _ hz).1 rfl
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · rcases lt_or_gt_of_ne hab with hlt | hgt
            · rw [max_eq_right hlt.le]
              exact ⟨List.mem_append.mpr (.inr hb),a,List.mem_append.mpr (.inl ha),hlt⟩
            · rw [max_eq_left hgt.le]
              exact ⟨List.mem_append.mpr (.inl ha),b,List.mem_append.mpr (.inr hb),hgt⟩
          · exact va.2 _ hz
      · exact va
    · exact va

end Tree

def labels : List Tree → List ℕ
  | [] => []
  | t :: ts => t.labels ++ labels ts

def keys : List Tree → List ℕ
  | [] => []
  | t :: ts => t.keys ++ keys ts

theorem forest_valid (ts : List Tree) (h : (labels ts).Nodup) :
    Tree.Valid (labels ts) (keys ts) := by
  induction ts with
  | nil => simp [Tree.Valid, labels, keys]
  | cons t ts ih =>
    obtain ⟨ht, hts, _⟩ := List.nodup_append.mp h
    exact Tree.valid_append h (t.valid_keys ht) (ih hts)

theorem no_repeated_key (ts : List Tree) (h : (labels ts).Nodup) :
    (keys ts).Nodup := (forest_valid ts h).1

/-- With distinct labels, at most h split terms have both minima at most h. -/
theorem rank_bound (ts : List Tree) (h : (labels ts).Nodup) (cut : ℕ) :
    ((keys ts).filter (· ≤ cut)).length ≤ cut := by
  have hn := (no_repeated_key ts h).filter (· ≤ cut)
  have hs : ((keys ts).filter (· ≤ cut)) ⊆ (List.range cut).map Nat.succ := by
    intro x hx
    obtain ⟨hx, hcut⟩ := List.mem_filter.mp hx
    obtain ⟨_,w,_,hw⟩ := (forest_valid ts h).2 x hx
    have hxc : x ≤ cut := of_decide_eq_true hcut
    exact List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩
  simpa using hn.length_le_of_subset hs

end PairForest

namespace PairForest
namespace Tree

/-- A split is retained precisely when both branches include a small label. -/
theorem key_threshold (e o : Tree) (h : ℕ) :
    (∃ k, key e o = some k ∧ k ≤ h) ↔
      (∃ a ∈ e.labels, a ≤ h) ∧ (∃ b ∈ o.labels, b ≤ h) := by
  constructor
  · rintro ⟨k,hk,hkh⟩
    unfold key at hk
    split at hk
    · rename_i he
      split at hk
      · rename_i ho
        cases hk
        obtain ⟨ha,hb⟩ := max_le_iff.mp hkh
        exact ⟨⟨_,List.mem_toFinset.mp (Finset.min'_mem _ he),ha⟩,
               ⟨_,List.mem_toFinset.mp (Finset.min'_mem _ ho),hb⟩⟩
      · contradiction
    · contradiction
  · rintro ⟨⟨a,ha,hah⟩,⟨b,hb,hbh⟩⟩
    have ha' := List.mem_toFinset.mpr ha
    have hb' := List.mem_toFinset.mpr hb
    have he : e.labels.toFinset.Nonempty := ⟨a,ha'⟩
    have ho : o.labels.toFinset.Nonempty := ⟨b,hb'⟩
    rw [key, dite_eq_left he, dite_eq_left ho]
    exact ⟨_,rfl,max_le ((Finset.min'_le _ a ha').trans hah)
      ((Finset.min'_le _ b hb').trans hbh)⟩

variable {R : Type*} [CommSemiring R]

def mass (w : ℕ → R) : Tree → R
  | empty => 0
  | node v e o => w v + mass w e + mass w o

/-- Aggregate a function of one vertex and its two incoming subtrees. -/
def total (localTerm : ℕ → Tree → Tree → R) : Tree → R
  | empty => 0
  | node v e o => localTerm v e o + total localTerm e + total localTerm o

/-- Ordered pairs with at least one endpoint at the first meeting site. -/
def direct (w : ℕ → R) (v : ℕ) (e o : Tree) : R :=
  (w v)^2 + 2 * w v * (e.mass w + o.mass w)

/-- Ordered pairs reaching the meeting site from different branches. -/
def cross (w : ℕ → R) (_v : ℕ) (e o : Tree) : R :=
  2 * e.mass w * o.mass w

def kept (w : ℕ → R) (h : ℕ) (v : ℕ) (e o : Tree) : R :=
  if (key e o).any (· ≤ h) then cross w v e o else 0

def omitted (w : ℕ → R) (h : ℕ) (v : ℕ) (e o : Tree) : R :=
  if (key e o).any (· ≤ h) then 0 else cross w v e o

theorem retained_iff (e o : Tree) (h : ℕ) :
    (key e o).any (· ≤ h) = true ↔
      (∃ a ∈ e.labels, a ≤ h) ∧ (∃ b ∈ o.labels, b ≤ h) := by
  rw [← key_threshold]
  cases key e o with
  | none => simp
  | some k => simp

theorem mass_sq (t : Tree) (w : ℕ → R) :
    (t.mass w)^2 = t.total (direct w) + t.total (cross w) := by
  induction t with
  | empty => simp [mass, total]
  | node v e o ie io =>
    rw [mass, total, total]
    unfold direct cross at *
    calc
      _ = ((w v)^2 + 2 * w v * (e.mass w + o.mass w))
          + 2 * e.mass w * o.mass w + (e.mass w)^2 + (o.mass w)^2 := by ring
      _ = _ := by rw [ie,io]; ring

theorem split_cut (t : Tree) (w : ℕ → R) (h : ℕ) :
    t.total (cross w) = t.total (kept w h) + t.total (omitted w h) := by
  induction t with
  | empty => simp [total]
  | node v e o ie io =>
    rw [total, total, total, ie, io, kept, omitted]
    split <;> ring

end Tree

variable {R : Type*} [CommSemiring R]

/-- Add one statistic per root. -/
def across (f : Tree → R) : List Tree → R
  | [] => 0
  | t :: ts => f t + across f ts

/-- Ordered first-meeting decomposition for a forest of exits. -/
theorem pair_identity (ts : List Tree) (w : ℕ → R) :
    across (fun t => (t.mass w)^2) ts =
      across (Tree.total (Tree.direct w)) ts +
      across (Tree.total (Tree.cross w)) ts := by
  induction ts with
  | nil => simp [across]
  | cons t ts ih =>
    rw [across, across, across, ih, Tree.mass_sq]
    ring

/-- Exact error term when retaining at most h split terms in a forest
with distinct labels. The counting result is 'rank_bound'. -/
theorem pair_cut (ts : List Tree) (w : ℕ → R) (h : ℕ) :
    across (fun t => (t.mass w)^2) ts =
      across (Tree.total (Tree.direct w)) ts +
      across (Tree.total (Tree.kept w h)) ts +
      across (Tree.total (Tree.omitted w h)) ts := by
  rw [pair_identity, add_assoc]
  congr 1
  induction ts with
  | nil => simp [across]
  | cons t ts ih =>
    rw [across, across, across, ih, Tree.split_cut t w h]
    ring

/-- Unit weights recover the count identity with term
1 + 2(A_e + A_o) + 2 A_e A_o at each vertex. -/
theorem pair_count (ts : List Tree) :
    across (fun t => (t.mass (fun _ => (1 : ℕ)))^2) ts =
      across (Tree.total (fun _ e o =>
        1 + 2 * (e.mass (fun _ => (1 : ℕ)) + o.mass (fun _ => 1)))) ts +
      across (Tree.total (Tree.cross (fun _ => (1 : ℕ)))) ts := by
  exact pair_identity ts (fun _ => (1 : ℕ))

/-- The counting version of the very same mask used in 'Tree.kept'. -/
def splitIndicator (h : ℕ) (_v : ℕ) (e o : Tree) : ℕ :=
  if (Tree.key e o).any (· ≤ h) then 1 else 0

lemma indicators_eq (t : Tree) (h : ℕ) :
    t.total (splitIndicator h) = (t.keys.filter (· ≤ h)).length := by
  induction t with
  | empty => simp [Tree.total, Tree.keys]
  | node v e o ie io =>
    rw [Tree.total, ie, io, Tree.keys, splitIndicator]
    cases Tree.key e o with
    | none => simp
    | some k =>
      by_cases hk : k ≤ h
      · simp [hk, Nat.add_comm, Nat.add_assoc]
      · simp [hk]

theorem retained_count (ts : List Tree) (h : ℕ) :
    across (Tree.total (splitIndicator h)) ts =
    ((keys ts).filter (· ≤ h)).length := by
  induction ts with
  | nil => simp [across, keys]
  | cons t ts ih =>
    rw [across, indicators_eq, ih, keys, List.filter_append, List.length_append]

theorem retained_bound (ts : List Tree) (hn : (labels ts).Nodup) (h : ℕ) :
    across (Tree.total (splitIndicator h)) ts ≤ h := by
  rw [retained_count]
  exact rank_bound ts hn h

/- The exit at 17 under ceiling 22 has seven starts. Its only split is at
11, with the two incoming branches through 22 and 7. -/
private def sample : Tree :=
  .node 17 .empty
    (.node 11 (.node 22 .empty .empty)
      (.node 7 (.node 14 .empty (.node 9 (.node 18 .empty .empty) .empty)) .empty))

example : sample.mass (fun _ => (1 : ℕ)) = 7 := by decide
example : sample.keys = [22] := by decide
example : sample.total (Tree.kept (fun _ => (1 : ℕ)) 21) = 0 := by decide
example : sample.total (Tree.kept (fun _ => (1 : ℕ)) 22) = 8 := by decide

#print axioms retained_bound
#print axioms no_repeated_key
#print axioms rank_bound
#print axioms Tree.retained_iff
#print axioms pair_identity
#print axioms pair_count
#print axioms pair_cut

end PairForest
