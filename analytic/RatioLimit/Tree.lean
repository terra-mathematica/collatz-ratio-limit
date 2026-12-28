import RatioLimit.Front
import RatioLimit.Prefix

/- Pointwise comparison for finite compressed inverse trees.  We permit local
   labels at distinct live vertices to be refreshed independently subject
   only to agreement modulo three with the inverse step.  In particular the
   estimate is uniform over all consistent 3-adic labels. -/
namespace RL
open Front
noncomputable section

def RealBand (Y : ℝ) (K : ℕ) : Prop := 1 < 2^K*Y ∧ 2^K*Y ≤ 2

/-- A compressed vertex at real height Y.  Its K unrestricted steps are
    numbered 1,...,K.  A slot may be absent, terminal, or a live subtree.
    `m` counts vertices and `q` gives rejected mass in units of local height. -/
structure TreeNode (Y : ℝ) (z K : ℕ) where
  unit : z%3 ≠ 0
  pos : 0 < Y
  length_pos : 1 ≤ K
  band : RealBand Y K
  cut : ℕ
  lo : K < cut
  valid : admissible z cut
  first : ∀ i, K < i → i < cut → ¬admissible z i
  f : ℕ → ℕ
  bands : ∀ e, 1 ≤ e → e ≤ K → admissible z e → RealBand (2^e*Y/3) (f e)
  childZ : ℕ → ℕ
  childLabel : ∀ e, 1 ≤ e → e ≤ K → admissible z e → childZ e %3 = child z e %3
  m : ℕ → ℕ
  q : ℕ → ℝ
  terminal : ∀ e, 1 ≤ e → e ≤ K → dead z e → m e = f e ∧ q e = 0
  absent : ∀ e, 1 ≤ e → e ≤ K → ¬admissible z e → m e = 0 ∧ q e = 0

def qsum (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | e+1 => qsum q e + q (e+1)

/-- Inductive generation enforces finiteness. Child normalized masses
    add without a factor since (3/2^e) cancels the inverse height change.
    The local front sums the geometric tail starting at `cut`. -/
inductive LiveTree : ℝ → ℕ → ℕ → ℕ → ℝ → Prop
  | node {Y : ℝ} {z K : ℕ} (r : TreeNode Y z K)
    (sub : ∀ e, 1 ≤ e → e ≤ K → admissible z e → ¬dead z e →
      LiveTree (2^e*Y/3) (r.childZ e) (r.f e) (r.m e) (r.q e)) :
    LiveTree Y z K (K+slots r.m K) (4 / (2^r.cut * Y) + qsum r.q K)

def UnitTree (y Φ R : ℝ) : Prop :=
  ∃ z K M Q, LiveTree y z K M Q ∧ Φ = y*(M:ℝ) ∧ R = y*Q

/- On a finite collection of dyadic brackets we round Y *up*; this
   preserves both endpoint conventions exactly and makes Front applicable. -/
private theorem band_round {Y : ℝ} {d k m : ℕ}
    (hk : k ≤ m) (lo : (d:ℝ) < 2^k*Y) (hi : 2^k*Y ≤ 2*(d:ℝ)) :
    Band ⌈Y*2^m⌉₊ (d*2^m) k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold Band
  rw [pow_add (2:ℕ) k l]
  constructor
  · have h : (d:ℝ)*(2^k*2^l) < 2^k*(⌈Y*2^(k+l)⌉₊ : ℝ) := by
      calc
        _ < (2^k*Y)*(2^k*2^l) := mul_lt_mul_of_pos_right lo (by positivity)
        _ = 2^k*(Y*2^(k+l)) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    exact_mod_cast h
  · have h : ⌈Y*2^(k+l)⌉₊ ≤ 2*d*2^l := by
      rw [Nat.ceil_le]
      push_cast
      rw [pow_add, ← mul_assoc, mul_comm Y]
      exact mul_le_mul_of_nonneg_right hi (by positivity)
    calc
      _ ≤ 2^k*(2*d*2^l) := Nat.mul_le_mul_left _ h
      _ = _ := by ring

private theorem tree_local_cost {Y : ℝ} {z K : ℕ} (r : TreeNode Y z K) :
    2*K + 11 + slots (deadWeight z r.f) K + 11*deadCount z K ≤
      20 + slots (paid z K r.f) K + 11*degree z K := by
  let m := K + (Finset.range (K+1)).sup (fun e => r.f e + e)
  let A := ⌈Y*2^m⌉₊
  have p : Band A (2^m) K := by
    have H := band_round (Y := Y) (d := 1) (show K ≤ m by unfold m; omega)
      (by simpa using r.band.1) (by simpa using r.band.2)
    simpa [A] using H
  have c : ∀ e, 1 ≤ e → e ≤ K → admissible z e → Band (2^e*A) (3*2^m) (r.f e) := by
    intro e he ek a
    have h : r.f e + e ≤ m := le_trans
      (Finset.le_sup (f := fun i => r.f i + i) (Finset.mem_range.mpr (Nat.lt_succ_of_le ek)))
      (Nat.le_add_left _ _)
    obtain ⟨b₁,b₂⟩ := r.bands e he ek a
    have H := band_round (Y := Y) (d := 3) h
      (by rw [pow_add]; push_cast; linarith)
      (by rw [pow_add]; push_cast; linarith)
    unfold Band at H ⊢
    rw [pow_add (2:ℕ) (r.f e) e, mul_assoc] at H
    exact H
  let R : Front.Row := ⟨z,r.unit,A,2^m,K,r.length_pos,p,r.f,c⟩
  have h := rowCounts [R]
  simp only [W,E,D,H,V,sumRows,R,List.length_cons,List.length_nil,Nat.add_zero] at h
  omega

private theorem tree_front {Y : ℝ} {z K : ℕ} (r : TreeNode Y z K) :
    1/2 ≤ 4 / (2^r.cut * Y) ∧ 4 / (2^r.cut * Y) ≤ 2 := by
  obtain ⟨e,hl,hh,ha,_⟩ := firstRejected z K r.unit
  have hi : r.cut ≤ K+2 := by
    by_contra ht
    exact r.first e hl (by omega) ha
  have hY := r.pos
  have l := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show K+1 ≤ r.cut from r.lo)) hY.le
  have u := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hi) hY.le
  rw [pow_succ] at l
  rw [pow_add] at u
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [r.band.1,r.band.2]

private theorem tree_children {Y : ℝ} {z K : ℕ} (r : TreeNode Y z K)
    (ih : ∀ e, 1 ≤ e → e ≤ K → admissible z e → ¬dead z e →
      0 < 2^e*Y/3 ∧ 0 < r.q e ∧ r.q e ≤ 2*(r.m e:ℝ) ∧
        (r.m e:ℝ)+r.f e+11 ≤ 40*r.q e) (k : ℕ) (hk : k ≤ K) :
    0 ≤ qsum r.q k ∧ qsum r.q k ≤ 2*(slots r.m k:ℝ) ∧
    (slots r.m k:ℝ) + slots (paid z K r.f) k + 11*degree z k ≤
      40*qsum r.q k + slots (deadWeight z r.f) k + 11*deadCount z k := by
  unfold degree deadCount
  induction k with
  | zero => simp [slots,qsum,count]
  | succ k h =>
    obtain ⟨hl,hu,hc⟩ := h (by omega)
    simp only [slots,qsum,count,paid,live,deadWeight,ite_eq_left hk]
    by_cases d : (2^(k+1)*z)%9 = 1
    · have a : (2^(k+1)*z)%3 = 1 := by omega
      obtain ⟨hm,hq⟩ := r.terminal (k+1) (by omega) hk d
      simp only [ite_eq_left d,ite_eq_left a,hm,hq,Nat.cast_add,Nat.cast_one,zero_mul,Nat.cast_zero]
      have hp : (0:ℝ) ≤ r.f (k+1) := by positivity
      refine ⟨by linarith, by linarith, by linarith⟩
    · by_cases a : (2^(k+1)*z)%3 = 1
      · obtain ⟨_,hql,hqu,hqc⟩ := ih (k+1) (by omega) hk a d
        simp only [ite_eq_right d,ite_eq_left a,Nat.cast_add,Nat.cast_one,one_mul,Nat.cast_zero]
        refine ⟨by linarith, by linarith, by linarith⟩
      · obtain ⟨hm,hq⟩ := r.absent (k+1) (by omega) hk a
        simp only [ite_eq_right d,ite_eq_right a,hm,hq,zero_mul,add_zero]
        exact ⟨hl,hu,hc⟩

theorem liveTree_bounds {Y : ℝ} {z K M : ℕ} {Q : ℝ} (h : LiveTree Y z K M Q) :
    0 < Y ∧ 0 < Q ∧ Q ≤ 2*(M:ℝ) ∧ (M:ℝ)+K+11 ≤ 40*Q := by
  induction h with
  | @node Y z K r _ ih =>
    obtain ⟨hl,hu,hc⟩ := tree_children r ih K le_rfl
    obtain ⟨hfl,hfu⟩ := tree_front r
    have hp : (1:ℝ) ≤ K := by exact_mod_cast r.length_pos
    have hd : 2*(K:ℝ)+11 + slots (deadWeight z r.f) K + 11*deadCount z K ≤
        20 + slots (paid z K r.f) K + 11*degree z K := by exact_mod_cast tree_local_cost r
    push_cast
    exact ⟨r.pos,by linarith,by linarith,by linarith⟩

theorem unitTree_bounds {y Φ R : ℝ} (h : UnitTree y Φ R) :
    0 < R ∧ 0 < Φ ∧ R ≤ 2*Φ ∧ Φ ≤ 40*R := by
  obtain ⟨z,K,M,Q,h,rfl,rfl⟩ := h
  obtain ⟨hy,hq,hu,hc⟩ := liveTree_bounds h
  have hm : 0 < (M:ℝ) := by linarith
  have ht : (M:ℝ) ≤ 40*Q := by linarith [Nat.cast_nonneg (α := ℝ) K]
  refine ⟨by positivity,by positivity,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hu hy.le]
  · linarith [mul_le_mul_of_nonneg_left ht hy.le]

theorem unitTree_weight {y Φ R c : ℝ} (h : UnitTree y Φ R) :
    (Φ-c*R)^2/R ≤ (40+|c|)*|Φ-c*R| := by
  obtain ⟨hr,hp,_,hc⟩ := unitTree_bounds h
  have ht : |Φ-c*R| ≤ (40+|c|)*R := by
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_of_pos hp, abs_of_pos hr]
    linarith
  rw [div_le_iff₀ hr, ← sq_abs]
  linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (Φ-c*R))]

end
end RL
