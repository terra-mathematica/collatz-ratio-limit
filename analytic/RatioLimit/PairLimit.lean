import RatioLimit.PairWords

/-!
The block representation is a reindexing of words. We first prove the
bijection at any fixed prefix and suffix lengths, then let finite prefix
and total boxes exhaust the sum. No rearrangement of a divergent series
is used.
-/

open Filter Finset Cuts
open scoped Classical Topology
noncomputable section
namespace RL

variable {j : ℕ}

private theorem pairUpTo_inj (w v : List ℕ) (s s' : Fin j → ℕ)
    (t : ∀ i, Fin (s i + 1)) (t' : ∀ i, Fin (s' i + 1)) (u : ℕ) (hu : u ≤ j)
    (he : pairUpTo w s t u = pairUpTo v s' t' u) :
    w = v ∧ ∀ i : Fin j, i.val < u → s i = s' i ∧ (t i).val = (t' i).val := by
  induction u with
  | zero => simpa [pairUpTo] using he
  | succ u ih =>
    rw [pairUpTo_succ w s t u hu, pairUpTo_succ v s' t' u hu, List.cons.injEq,
      List.cons.injEq] at he
    obtain ⟨h₁,h₂,h₃⟩ := he
    obtain ⟨hw,hpre⟩ := ih (by omega) h₃
    refine ⟨hw, fun i hi => ?_⟩
    by_cases h : i.val = u
    · have h' : i = ⟨u,hu⟩ := Fin.ext h
      subst i
      have := (t ⟨u,hu⟩).isLt
      have := (t' ⟨u,hu⟩).isLt
      exact ⟨by omega,h₁⟩
    · exact hpre i (by omega)

abbrev PairData (j : ℕ) := (s : Fin j → ℕ) × (∀ i, Fin (s i+1))

def unpackPairs (p : List ℕ × PairData j) : List ℕ := pairWord p.1 p.2.fst p.2.snd

theorem unpackPairs_injective (j : ℕ) : Function.Injective (@unpackPairs j) := by
  rintro ⟨w,s,t⟩ ⟨v,s',t'⟩ he
  obtain ⟨hw,hst⟩ := pairUpTo_inj w v s s' t t' j le_rfl he
  have hs : s = s' := funext (fun i => (hst i i.isLt).1)
  subst s'
  have ht : t = t' := funext (fun i => Fin.ext (hst i i.isLt).2)
  rw [hw,ht]

private def encodePairs (p : Fin j → ℕ × ℕ) : PairData j :=
  ⟨fun i => (p i).1 + (p i).2, fun i => ⟨(p i).1, by dsimp; omega⟩⟩

private def appendPairs (w : List ℕ) (p : Fin j → ℕ × ℕ) (u : ℕ) : List ℕ :=
  pairUpTo w (encodePairs p).fst (encodePairs p).snd u

private theorem appendPairs_succ (w : List ℕ) (p : Fin j → ℕ × ℕ) (u : ℕ) (hu : u < j) :
    appendPairs w p (u+1) =
      (p ⟨u,hu⟩).1 :: (p ⟨u,hu⟩).2 :: appendPairs w p u := by
  unfold appendPairs
  rw [pairUpTo_succ _ _ _ u hu]
  simp [encodePairs]

private theorem appendPairs_congr (w : List ℕ) (p q : Fin j → ℕ × ℕ) (u : ℕ) (hu : u ≤ j)
    (he : ∀ i : Fin j, i.val < u → p i = q i) :
    appendPairs w p u = appendPairs w q u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [appendPairs_succ w p u hu, appendPairs_succ w q u hu,
      he ⟨u,hu⟩ (Nat.lt_succ_self u), ih (by omega) (fun i h => he i (by omega))]

private theorem appendPairs_onto (r j u : ℕ) (hu : u ≤ j) (v : List ℕ)
    (hlen : v.length = r + 2*u) :
    ∃ (w : List ℕ) (p : Fin j → ℕ × ℕ), w.length = r ∧ appendPairs w p u = v := by
  induction u generalizing v with
  | zero =>
    exact ⟨v,fun _ => (0,0),by simpa using hlen,rfl⟩
  | succ u ih =>
    obtain _ | ⟨b,v⟩ := v
    · simp at hlen
    obtain _ | ⟨a,v⟩ := v
    · simp at hlen
      omega
    rw [List.length_cons, List.length_cons] at hlen
    obtain ⟨w,p,hw,hv⟩ := ih (by omega) v (by omega)
    let k : Fin j := ⟨u,hu⟩
    let q := Function.update p k (b,a)
    have hpre : appendPairs w q u = appendPairs w p u := by
      apply appendPairs_congr _ _ _ _ (by omega)
      intro i hi
      have h : i ≠ k := fun he => by rw [he] at hi; exact lt_irrefl u hi
      exact Function.update_of_ne h _ _
    have hq : q ⟨u,hu⟩ = (b,a) := Function.update_self _ _ _
    refine ⟨w,q,hw,?_⟩
    rw [appendPairs_succ _ _ _ hu, hpre, hv, hq]

theorem unpackPairs_onto (r j : ℕ) (v : List ℕ) (hlen : v.length = r + 2*j) :
    ∃ (w : List ℕ) (p : PairData j), w.length = r ∧ unpackPairs (w,p) = v := by
  obtain ⟨w,p,hw,hv⟩ := appendPairs_onto r j j le_rfl v hlen
  exact ⟨w,encodePairs p,hw,hv⟩

/-- Every gap in the prefix is at most k and every shifted total in the
    suffix is less than k. -/
def pairGrid (j k : ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset (fun _ : Fin j => range k)

def wordsGrid (r j k : ℕ) : Finset (List ℕ) :=
  ((prefixBox r k) ×ˢ ((pairGrid j k).sigma (fun s => (univ : Finset (∀ i, Fin (s i+1))))))
    |>.image unpackPairs

theorem wordsGrid_length (r j k : ℕ) (v : List ℕ) (h : v ∈ wordsGrid r j k) :
    v.length = r+2*j := by
  obtain ⟨⟨w,s,t⟩,hw,rfl⟩ := mem_image.mp h
  exact (pairWord_length w s t).trans
    (congrArg (fun m => m + 2*j) (mem_prefixBox.mp (mem_product.mp hw).1).1)

theorem wordsGrid_sum (r j k : ℕ) (f : List ℕ → ℝ) :
    ∑ v ∈ wordsGrid r j k, f v =
      ∑ w ∈ prefixBox r k, ∑ s ∈ pairGrid j k, ∑ t : ∀ i, Fin (s i+1), f (pairWord w s t) := by
  rw [wordsGrid, sum_image (unpackPairs_injective j).injOn, sum_product]
  refine sum_congr rfl ?_
  intro w _
  rw [sum_sigma]
  rfl

theorem wordsGrid_cover (r j : ℕ) (v : List ℕ) (hv : v.length = r+2*j) :
    ∀ᶠ k in atTop, v ∈ wordsGrid r j k := by
  obtain ⟨w,⟨s,t⟩,hw,he⟩ := unpackPairs_onto r j v hv
  refine eventually_atTop.2 ⟨max w.sum (univ.sup s) + 1, fun k hk => ?_⟩
  refine mem_image.mpr ⟨(w,⟨s,t⟩),mem_product.mpr ⟨?_,?_⟩,he⟩
  · apply mem_prefixBox.mpr
    exact ⟨hw,fun e hm => by have : e ≤ w.sum := List.le_sum_of_mem hm; omega⟩
  · refine mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_univ t⟩
    intro i
    apply mem_range.mpr
    have := Finset.le_sup (f := s) (mem_univ i)
    change s i < k
    omega

theorem wordsGrid_tendsto (n r j : ℕ) (hn : n = r+2*j) :
    Tendsto (fun k => (wordsGrid r j k).subtype (fun w : List ℕ => w.length = n)) atTop atTop := by
  apply tendsto_atTop.2
  intro S
  change ∀ᶠ k in atTop, ∀ w ∈ S, w ∈ (wordsGrid r j k).subtype (fun w : List ℕ => w.length = n)
  rw [eventually_all_finset]
  intro w _
  exact (wordsGrid_cover r j w.val (w.property.trans hn)).mono fun _ h => mem_subtype.mpr h

/-- Finite blocks converge simultaneously on every residue. Only
    summability at this fixed level is needed. -/
theorem wordMass_limit (F : ℝ → ℝ) (c y : ℝ) (n r j : ℕ) (hn : n=r+2*j)
    (hs : ∀ z, Summable (fun w : List ℕ => if w.length = n then wordMass F c y n w z else 0)) :
    ∃ seq : ℕ → Finset (List ℕ), ∃ boxes : ℕ → Finset (Fin j → ℕ),
      (∀ k w, w ∈ seq k → w.length = r) ∧
      ∀ z, Tendsto (fun k => block F c y n r (seq k) (boxes k) (pairMasks y n r j) z)
        atTop (𝓝 (∑' w : List ℕ, if w.length = n then wordMass F c y n w z else 0)) := by
  refine ⟨fun k => (prefixBox r k).filter (passing y n), pairGrid j, ?_, ?_⟩
  · exact fun _ _ h => (mem_prefixBox.mp (mem_filter.mp h).1).1
  intro z
  let f (w : List ℕ) := wordMass F c y n w z
  let target := {w : List ℕ | w.length = n}
  let l := ∑' w : List ℕ, if w.length = n then wordMass F c y n w z else 0
  have hsum : HasSum (f ∘ Subtype.val : target → ℝ) l := by
    rw [hasSum_subtype_iff_indicator]
    have hi : target.indicator f =
        fun w => if w.length = n then wordMass F c y n w z else 0 := by
      funext w
      by_cases hw : w.length = n <;> simp [target, hw, f]
    rw [hi]
    exact (hs z).hasSum
  have htend : Tendsto (fun S : Finset target => ∑ v ∈ S, f v.val) atTop (𝓝 l) := hsum
  refine (htend.comp (wordsGrid_tendsto n r j hn)).congr' (Eventually.of_forall ?_)
  intro k
  change (∑ v ∈ (wordsGrid r j k).subtype (fun w : List ℕ => w.length = n), f v.val) =
    block F c y n r ((prefixBox r k).filter (passing y n)) (pairGrid j k) (pairMasks y n r j) z
  rw [sum_subtype_of_mem f (fun w hw => (wordsGrid_length r j k w hw).trans hn.symm),
    wordsGrid_sum, block_pairWord F c y n r _ _ (fun _ hw => (mem_prefixBox.mp hw).1)]

end RL
