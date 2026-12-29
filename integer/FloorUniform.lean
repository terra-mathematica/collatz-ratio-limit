import FloorProgress
import PositiveLift
import PositiveTail

/-!
Uniform lower bound for all sufficiently deep ternary unit cylinders.
The selected mass stays positive on an entire fixed cylinder. One inverse
gap can move that cylinder to any unit with a uniformly bounded cost.
-/
namespace IntegerRoots.Gap.Floor
open RL Cuts Finset PositiveBlock Filter
open scoped Classical Topology
noncomputable section

def err (C K : ℝ) (n : ℕ) :=
  (((3 * span n : ℕ) : ℝ)+1)*(C+1)*
    (K/((n:ℝ)+1)^5 + 2*(999/1000:ℝ)^(n+1))

theorem approx :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, n ≤ q → q ≤ 2*n+2 →
      ∀ x : ℕ, H n x ≤ D (span n+q) x + err C K n := by
  obtain ⟨K,hk,hwin⟩ := Mix.digit_span 6
  obtain ⟨C,hc,hc'⟩ := chain_size
  refine ⟨C,2*K,hc.le,by positivity,?_⟩
  filter_upwards [hc',eventually_ge_atTop 20] with n hn hu
  intro q hq hq' x
  have hh := hwin n hu (2*n+2) (q-n) (by omega)
  rw [Nat.add_sub_of_le hq] at hh
  have he : ∑ y ∈ range (3^(2*n+2)), |D q y-D n y| ≤
      (3:ℝ)^(2*n+2) * (2*K/((n:ℝ)+1)^5 + 2*(999/1000:ℝ)^(n+1)) := by
    refine hh.trans (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg ?_ (by positivity))
      (by positivity))
    have hb : ((q-n:ℕ):ℝ) ≤ 2*((n:ℝ)+1) := by
      exact_mod_cast (show q-n ≤ 2*(n+1) by omega)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hb hk]
  have hb (w) (hw : w ∈ chain n) : total w ≤ 3 * span n := (chain_bounds hw).2
  have h := act_bound hc.le (chain_len n) hb hn (period_extend hq' (D_period q))
    (period_extend (show n ≤ 2*n+2 by omega) (D_period n)) he x
  have hm := (abs_le.mp h).1
  unfold H err
  linarith only [hm,act_le (chain_len n) q x]

theorem fixed_cylinder :
    ∃ (m y : ℕ) (b : ℝ), 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∀ x : ℕ,
      x ≡ y [MOD 3^m] → b ≤ D k x := by
  obtain ⟨c,hc,hbig⟩ := H_large
  obtain ⟨C,K,hc',hk,hs⟩ := H_step
  obtain ⟨U,V,hu,hv,ha⟩ := approx
  have hs' : Summable (err C K) := summable_error C K hc' hk
  have ha' : Summable (err U V) := summable_error U V hu hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hs.and ha).and ((ha'.tendsto_atTop_zero.eventually
      (gt_mem_nhds (show (0:ℝ)<c/4 by positivity))).and
      ((tendsto_sum_nat_add (err C K)).eventually
        (gt_mem_nhds (show (0:ℝ)<c/4 by positivity)))))
  obtain ⟨y,hy⟩ := hbig N
  refine ⟨span N+N,y,c/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (span N+N)] with k hkg
  intro x hx
  have hel : ∃ n : ℕ, k < span n+n := ⟨k+1,by omega⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find hel ≠ 0 from fun e => by
      have hh := Nat.find_spec hel
      rw [e,span] at hh
      omega)
  have hlo : span n+n ≤ k := le_of_not_gt (Nat.find_min hel (by omega : n < Nat.find hel))
  have hhi := Nat.find_spec hel
  rw [hn,span] at hhi
  have hn' : N ≤ n := by
    by_contra! h
    have hh : span (n+1) ≤ span N := by
      have hz := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_succ (Nat.succ_le_of_lt h))
      rw [← span_twice,← span_twice] at hz
      change 2*span (n+1) ≤ 2*span N at hz
      omega
    rw [span] at hh
    omega
  have hclose : H N x - H n x ≤ ∑' i : ℕ, err C K (i+N) := by
    let F := fun j => H (j+N) x
    have hsum : Summable (fun j => err C K (j+N)) := (summable_nat_add_iff N).mpr hs'
    have hh := hsum.sum_le_tsum (range (n-N)) (fun i _ =>
      show 0 ≤ err C K (i+N) by unfold err; positivity)
    have hne : H N x - H n x = F 0 - F (n-N) := by
      simp only [F,zero_add,Nat.sub_add_cancel hn']
    rw [hne,← Finset.sum_range_sub']
    apply le_trans _ hh
    apply Finset.sum_le_sum
    intro i _
    have ht := (hN (i+N) (by omega)).1.1 x
    rw [abs_sub_comm] at ht
    dsimp [F]
    rw [show i+1+N=i+N+1 by omega]
    exact (le_abs_self _).trans ht
  have hop := (hN n hn').1.2 (k-span n) (by omega) (by omega) x
  rw [Nat.add_sub_of_le (by omega : span n ≤ k)] at hop
  have hl : err U V n < c/4 := (hN n hn').2.1
  have hr : (∑' i : ℕ, err C K (i+N)) < c/4 := (hN N le_rfl).2.2
  rw [H_period N x y hx] at hclose
  linarith only [hl,hr,hy,hop,hclose]

theorem one_gap {x y m e : ℕ} (h : 2^(e+1)*x ≡ 3*y+1 [MOD 3^(m+1)]) :
    legal3 x [e] ∧ value x [e] ≡ y [MOD 3^m] := by
  have hh : 2^total [e]*x ≡ numerator [e] + 3^1*y [MOD 3^(1+m)] := by
    simpa [total,numerator,add_comm] using h
  have hl := leg_back (w:=[e]) rfl hh
  exact ⟨hl,(legal_mul rfl hl).mpr hh⟩

theorem uniform_reach (y m : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℕ, x%3 ≠ 0 → ∃ e : ℕ,
      a ≤ gain [e] ∧ legal3 x [e] ∧ value x [e] ≡ y [MOD 3^m] := by
  let S := (range (3^(m+1))).filter (fun x => x%3 ≠ 0)
  have hn : S.Nonempty := by
    exact ⟨1,mem_filter.mpr ⟨mem_range.mpr (one_lt_pow₀ (by decide) (by omega)),
        by decide⟩⟩
  choose e he using fun x (hx : x%3 ≠ 0) => PositiveBlock.reach x y m hx
  let E := fun x => if h : x%3≠0 then e x h else 0
  obtain ⟨u,_,hmin⟩ := Finset.exists_min_image S (fun x => gain [E x]) hn
  refine ⟨gain [E u],by unfold gain weight; positivity,?_⟩
  intro x hx
  let v := x%3^(m+1)
  have hm : v ≡ x [MOD 3^(m+1)] := Nat.mod_modEq _ _
  have hv : v % 3 ≠ 0 := by
    have hh : v%3 = x%3 :=
      Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega : m+1 ≠ 0)) hm
    exact hh ▸ hx
  have hv' : v ∈ S := mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),hv⟩
  refine ⟨E v,hmin _ hv',one_gap ?_⟩
  apply (hm.symm.mul_left (2^(E v+1))).trans
  simp only [E,dite_eq_left hv]
  exact he v hv

theorem uniform_digit_floor :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∀ x : ℕ, x%3 ≠ 0 → b ≤ digit x k := by
  obtain ⟨m,y,b,hb,h⟩ := fixed_cylinder
  obtain ⟨a,ha,hr⟩ := uniform_reach y m
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨a*b,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with k hk
  intro x hx
  obtain ⟨e,he,hl,hy⟩ := hr x hx
  have hp := act_le (S:={[e]}) (d:=1) (by simp) (k-1) x
  rw [act,sum_singleton,ite_eq_left hl,show 1+(k-1)=k by omega] at hp
  exact (mul_le_mul he (hN _ (by omega : N ≤ k-1) _ hy) hb.le (ha.le.trans he)).trans hp

theorem ratio_from_octaves {x : ℕ} (hx : x%3 ≠ 0) (ho : Octaves x) :
    Tendsto (fun y => y*M y x / R y x) (𝓝[>] (0:ℝ)) (𝓝 cStar) := by
  obtain ⟨b,hb,h⟩ := uniform_digit_floor
  exact ratio_of_octaves (by omega) ho hb (h.mono fun _ hk => hk x hx)
end
end IntegerRoots.Gap.Floor
