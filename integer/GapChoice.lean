import GapTest

/-!
Choose r = floor(a/2) and s = 64 floor(log₂ r). The polynomial modulus
bound uses exponent 130. The retained target power is two, which is
sufficient to sum over octaves.
-/

namespace IntegerRoots.Gap.Mix
open Finset Filter
open scoped Classical Topology
noncomputable section

def lead (r : ℕ) := 64*Nat.log 2 r

theorem lead_pos {r : ℕ} (hr : 2 ≤ r) : 0 < lead r := by
  have hh : 1 ≤ Nat.log 2 r :=
    Nat.le_log_of_pow_le (by decide) (by simpa using hr)
  unfold lead
  omega

theorem lead_mod {r : ℕ} (hr : 2 ≤ r) : (3:ℝ)^(lead r+1) ≤ (r:ℝ)^130 := by
  have hh : (2:ℝ)^Nat.log 2 r ≤ (r:ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 (show r ≠ 0 by omega)
  have he : (3:ℝ) ≤ (r:ℝ)^2 := by
    exact (by norm_num : (3:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr) _)
  have hu : (3:ℝ)^lead r ≤ (r:ℝ)^128 := by
    unfold lead
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ)^64 ≤ 2^128)
      (Nat.log 2 r)).trans ?_
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hh _
  rw [pow_succ,show (130:ℕ) = 128+2 by decide,pow_add _ 128 2]
  exact mul_le_mul hu he (by positivity) (by positivity)

theorem lead_fall {r : ℕ} (hr : 2 ≤ r) :
    (31/32:ℝ)^lead r ≤ 4 / (r:ℝ)^2 := by
  let L := Nat.log 2 r
  have hh : (r:ℝ) ≤ (2:ℝ)^(L+1) :=
    by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
  have hh' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hm : (31/32:ℝ)^lead r ≤ (1/4:ℝ)^L := by
    rw [lead,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  refine hm.trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
    (by positivity)).trans_eq ?_
  rw [pow_succ (2:ℝ) L,mul_pow,← pow_mul,Nat.mul_comm L,pow_mul,← mul_assoc,← mul_pow]
  norm_num

set_option maxRecDepth 4096 in
theorem exponential_dominates : ∀ᶠ r : ℕ in atTop, (r:ℝ)^262 ≤ 2^r := by
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one 262
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr
  change (r:ℝ)^262*(1/2:ℝ)^r < 1 at hr
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul] at hr
  exact hr.le

theorem lead_binary {r : ℕ} (hr : 2 ≤ r) : (2:ℝ)^lead r ≤ (r:ℝ)^130 :=
  (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) (lead r)).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.le_succ (lead r))).trans (lead_mod hr))

theorem lead_le {r : ℕ} (hr : 2 ≤ r) (he : (r:ℝ)^262 ≤ 2^r) :
    lead r ≤ r := by
  have hu : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hh := (lead_binary hr).trans ((pow_le_pow_right₀ hu (by decide : 130 ≤ 262)).trans he)
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hh

theorem loss_bound {r a : ℕ} (hr : 2 ≤ r) (ha : r+r ≤ a) (he : (r:ℝ)^262 ≤ 2^r) :
    loss a (lead r) r ≤ 265 / (r:ℝ)^2 := by
  let s := lead r
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hr0 : (0:ℝ) < r := by linarith
  have hs : (2:ℝ)^s ≤ (r:ℝ)^130 := lead_binary hr
  have hs' : (3:ℝ)^(s+1) ≤ (r:ℝ)^130 := lead_mod hr
  have hm : 5*(2:ℝ)^s*(period r (s+1):ℝ) ≤ 5*(r:ℝ)^260*2^r := by
    unfold period
    push_cast
    calc
      _ ≤ 5*(r:ℝ)^130*(2^r*(r:ℝ)^130) := by gcongr
      _ = _ := by rw [show (260:ℕ) = 130+130 by decide,pow_add]; ring
  have hv : 2*(2:ℝ)^(s+r+1) ≤ 4*(r:ℝ)^260*2^r := by
    have hu := hs.trans (pow_le_pow_right₀ hr' (by decide : 130 ≤ 260))
    rw [pow_succ,pow_add]
    calc
      _ = 4*(2:ℝ)^s*2^r := by ring
      _ ≤ _ := by gcongr
  have hL : (5*2^s*period r (s+1)+2*2^(s+r+1):ℝ)/2^a ≤ 9/(r:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_right (add_le_add hm hv) (by positivity)).trans ?_
    have ht : (2:ℝ)^r*2^r ≤ 2^a := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) ha
    calc
      _ = 9*(r:ℝ)^262*2^r := by rw [show (262:ℕ) = 260+2 by decide,pow_add];ring
      _ ≤ 9*(2^r*2^r) := by rw [← mul_assoc];gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by norm_num)
  unfold loss
  refine (add_le_add hL (mul_le_mul_of_nonneg_left (lead_fall hr) (by norm_num : (0:ℝ) ≤ 64))).trans_eq ?_
  ring

/-- The arithmetic and geometric losses together give a summable
signed estimate for each fixed target and all admissible heights. -/
theorem marked_square {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ a : ℕ, N ≤ a →
      ∀ y : ℝ, 0 < y → y ≤ 1 →
      ∀ e : ℕ × ℕ → ℝ, (∀ p, |e p| ≤ 1) →
      ∀ b : Trit 1 → ℝ, (∑ i, b i = 0) → (∀ i, |b i| ≤ 1) →
      |markedTotal a n y e b| ≤ C / ((a:ℝ)+1)^2 := by
  obtain ⟨K,hk,H⟩ := budget_power (2+130) 130
  obtain ⟨L,hL⟩ := eventually_atTop.mp (H.and exponential_dominates)
  have hn' := normal_pos hn
  refine ⟨9*(normal n)*(K+265),by positivity,2*L+4,?_⟩
  intro a ha y hy hu e he b hz hb
  let r := a/2
  have hr : 2 ≤ r := by unfold r; omega
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ha' : r+r ≤ a := by unfold r;omega
  obtain ⟨hh,hx⟩ := hL r (by unfold r; omega)
  have hs : lead r+r ≤ a := by have := lead_le hr hx; omega
  have ht (p : ℕ) (hp : p ≤ lead r) :
      3^p * totalBudget r (p+1) ≤ K/(r:ℝ)^2 := by
    have hu₁ : (3:ℝ)^(p+1) ≤ (r:ℝ)^130 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : p+1 ≤ lead r+1)).trans
        (lead_mod hr)
    have hu₂ : (3:ℝ)^p ≤ (r:ℝ)^130 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : p ≤ lead r+1)).trans
        (lead_mod hr)
    refine (mul_le_mul hu₂ (hh _ hu₁) (totalBudget_nonneg _ _) (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
  have hl := marked_bound_of_prefix hn (lead_pos hr) hs hy hu he hz hb ht
  refine hl.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (loss_bound hr ha' hx))
    hn'.le).trans ?_)
  rw [← add_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hw : (a:ℝ)+1 ≤ 3*r :=
    by exact_mod_cast (show a+1 ≤ 3*r by unfold r;omega)
  calc
    _ ≤ normal n * (K+265) * (3*(r:ℝ))^2 := by gcongr
    _ = _ := by ring

end
end IntegerRoots.Gap.Mix
