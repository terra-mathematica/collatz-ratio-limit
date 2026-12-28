import Std
/- Finite arithmetic for the rejected-child front. A height Y=A/B is
   specified by the dyadic bracket in Band. All estimates are cleared
   of denominators. A trit label may be represented by any natural
   number with the required residue modulo nine. -/
namespace Front

def Band (A B K : Nat) : Prop := B < 2^K*A ∧ 2^K*A ≤ 2*B

def admissible (z e : Nat) : Prop := (2^e*z)%3 = 1
def dead (z e : Nat) : Prop := (2^e*z)%9 = 1
def child (z e : Nat) := (2^e*z-1)/3

theorem deadTest {z e : Nat} (a : admissible z e) :
    dead z e ↔ child z e % 3 = 0 := by
  unfold admissible at a
  unfold dead child
  omega

theorem sibling {z e : Nat} (h : dead z e) :
    admissible z (e+2) ∧ child z (e+2)%3 = 1 := by
  unfold dead at h
  unfold admissible child
  rw [Nat.pow_add,Nat.mul_comm (2^e) (2^2),Nat.mul_assoc]
  change (4*(2^e*z))%3 = 1 ∧ (4*(2^e*z)-1)/3%3 = 1
  omega

theorem shortDead {A B K e k : Nat} (b : Band A B K)
    (miss : K < e+2) (c : Band (2^e*A) (3*B) k) : k ≤ 3 := by
  unfold Band at b c
  rw [← Nat.mul_assoc, ← Nat.pow_add] at c
  by_cases hk : k ≤ 3
  · exact hk
  · have l : K+3 ≤ k+e := by omega
    have d := Nat.mul_le_mul_right A
      (Nat.pow_le_pow_right (by decide : 2 > 0) l)
    rw [Nat.pow_add,Nat.mul_comm (2^K) (2^3),Nat.mul_assoc] at d
    change 8*(2^K*A) ≤ 2^(k+e)*A at d
    omega

private theorem uniqueBand {A B K L : Nat} (a : Band A B K)
    (b : Band A B L) : K ≤ L := by
  unfold Band at a b
  by_cases t : K ≤ L
  · exact t
  · have d := Nat.mul_le_mul_right A
       (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : L+1 ≤ K))
    rw [Nat.pow_succ,Nat.mul_comm (2^L) 2,Nat.mul_assoc] at d
    omega

theorem siblingCost {A B e k l : Nat}
    (c : Band (2^e*A) (3*B) k) (s : Band (2^(e+2)*A) (3*B) l) :
    k = l+2 := by
  have t : Band (2^e*A) (3*B) (l+2) := by
    unfold Band at s ⊢
    rw [Nat.pow_add 2 e 2,Nat.mul_comm (2^e) (2^2),Nat.mul_assoc] at s
    rw [Nat.pow_add 2 l 2,Nat.mul_assoc]
    exact s
  exact Nat.le_antisymm (uniqueBand c t) (uniqueBand t c)

theorem charge {z e A B K k : Nat} (p : Band A B K)
    (d : dead z e) (c : Band (2^e*A) (3*B) k) :
    k ≤ 3 ∨ (e+2 ≤ K ∧ admissible z (e+2) ∧ child z (e+2)%3 ≠ 0 ∧
              Band (2^(e+2)*A) (3*B) (k-2)) := by
  by_cases h : k ≤ 3
  · exact Or.inl h
  · obtain ⟨a,b⟩ := sibling d
    have m : e+2 ≤ K := by
      by_cases mm : e+2 ≤ K
      · exact mm
      · exact False.elim (h (shortDead p (by omega) c))
    refine Or.inr ⟨m,a,by omega,?_⟩
    unfold Band at c ⊢
    rw [Nat.pow_add 2 e 2, Nat.mul_comm (2^e) (2^2), Nat.mul_assoc,
        ← Nat.mul_assoc (2^(k-2)) (2^2), ← Nat.pow_add, show k-2+2 = k by omega]
    exact c

private theorem unitPower (k z : Nat) (u : z%3 ≠ 0) : (2^k*z)%3 ≠ 0 := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    omega

def count (m z : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => count m z k + (if (2^(k+1)*z)%m = 1 then 1 else 0)

def degree (z k : Nat) := count 3 z k
def deadCount (z k : Nat) := count 9 z k

private theorem next (k z : Nat) (u : z%3 ≠ 0) :
    degree z (k+2) = degree z k + 1 := by
  have t := unitPower (k+1) z u
  unfold degree
  rw [count,count,Nat.pow_succ 2 (k+1),Nat.mul_comm (2^(k+1)) 2,Nat.mul_assoc]
  split <;> split <;> omega

theorem degreeBound (z : Nat) (u : z%3 ≠ 0) (k : Nat) :
    k ≤ 2*degree z k + 1 := by
  match k with
  | 0 => omega
  | 1 => omega
  | j+2 =>
    have := degreeBound z u j
    rw [next j z u]
    omega

private theorem deadStep (k z : Nat) (u : z%3 ≠ 0) :
    deadCount z (k+4) ≤ deadCount z k + 1 := by
  have t := unitPower (k+1) z u
  unfold deadCount
  rw [count,count,count,count, Nat.pow_succ 2 (k+3), Nat.pow_succ 2 (k+2),
      Nat.pow_succ 2 (k+1)]
  simp only [Nat.mul_assoc, Nat.mul_left_comm (2^(k+1)) 2]
  split <;> split <;> split <;> split <;> omega

theorem deadBound (z : Nat) (u : z%3 ≠ 0) (k : Nat) :
    2*deadCount z k ≤ degree z k + 1 := by
  match k with
  | 0 => simp [degree,deadCount,count]
  | 1 =>
    unfold degree deadCount
    simp only [count, Nat.zero_add, Nat.pow_one]
    split <;> split <;> omega
  | 2 =>
    rw [next 0 z u]
    have := deadStep 0 z u
    unfold deadCount at *
    rw [count,count] at this
    simp only [count] at this ⊢
    omega
  | 3 =>
    rw [next 1 z u]
    have := deadStep 0 z u
    unfold deadCount at *
    rw [count] at this
    simp only [count] at this ⊢
    omega
  | j+4 =>
    have h := deadBound z u j
    have := deadStep j z u
    rw [next (j+2) z u,next j z u]
    omega

/- First rejected exponent and the y-free form of the front estimate.
   If y=Y0/Z0, then the front value is 4*y*B/(2^e*A). -/
theorem firstRejected (z K : Nat) (u : z%3 ≠ 0) :
    ∃ e, K < e ∧ e ≤ K+2 ∧ admissible z e ∧
       ∀ j, K < j → j < e → ¬ admissible z j := by
  by_cases a : admissible z (K+1)
  · exact ⟨K+1,by omega,by omega,a,by intros; omega⟩
  · have t := unitPower (K+1) z u
    have b : admissible z (K+2) := by
      unfold admissible at a ⊢
      rw [Nat.pow_succ 2 (K+1),Nat.mul_comm (2^(K+1)) 2,Nat.mul_assoc]
      omega
    refine ⟨K+2,by omega,by omega,b,?_⟩
    intro j h h'
    rw [show j=K+1 by omega]
    exact a

theorem frontBounds {A B K e : Nat} (b : Band A B K) (lo : K < e) (hi : e ≤ K+2) :
    2^e*A ≤ 8*B ∧ 4*B ≤ 2*(2^e*A) := by
  unfold Band at b
  have x := Nat.mul_le_mul_right A
      (Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : K+1 ≤ e))
  have y := Nat.mul_le_mul_right A
      (Nat.pow_le_pow_right (by decide : 2 > 0) hi)
  rw [Nat.pow_succ,Nat.mul_comm (2^K) 2,Nat.mul_assoc] at x
  rw [Nat.pow_add 2 K 2,Nat.mul_comm (2^K) (2^2),Nat.mul_assoc] at y
  change 2^e*A ≤ 4*(2^K*A) at y
  omega

/- Sums over slots e=1,...,K. A dead child's cost above three
   is paid by a unique live slot e+2. -/
def slots (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => slots f k + f (k+1)

private theorem shifted (f : Nat → Nat) (k : Nat) :
    slots (fun i => f (i+2)) k + slots f 2 = slots f (k+2) := by
  induction k with
  | zero => simp [slots]
  | succ k ih =>
    rw [slots, Nat.succ_add]
    conv => rhs; rw [slots]
    rw [← ih]
    exact Nat.add_right_comm _ _ _

def live (z e : Nat) :=
  if (2^e*z)%3 = 1 then (if (2^e*z)%9 = 1 then 0 else 1) else 0
def excess (z : Nat) (f : Nat → Nat) (e : Nat) :=
  if (2^e*z)%9 = 1 then f e - 3 else 0

def paid (z K : Nat) (f : Nat → Nat) (e : Nat) :=
  if e ≤ K then live z e * f e else 0

theorem localCost {A B K z : Nat} {f : Nat → Nat} (p : Band A B K)
    (bands : ∀ e, 1 ≤ e → e ≤ K → admissible z e → Band (2^e*A) (3*B) (f e)) :
    slots (excess z f) K ≤ slots (paid z K f) K := by
  have point : ∀ e, 1 ≤ e → e ≤ K →
      excess z f e ≤ paid z K f (e+2) := by
    intro e he ek
    unfold excess
    split
    · rename_i d
      have a : admissible z e := by unfold admissible; omega
      rcases charge p (show dead z e from d) (bands e he ek a) with h|⟨b,c,s,q⟩
      · omega
      · have fe := uniqueBand q (bands (e+2) (by omega) b c)
        have q' : (2^(e+2)*z)%9 ≠ 1 := fun hd => s ((deadTest c).mp hd)
        unfold paid live
        simp [b,show (2^(e+2)*z)%3 = 1 from c,q']
        omega
    · exact Nat.zero_le _
  have sub : ∀ k, k ≤ K → slots (excess z f) k ≤ slots (fun i => paid z K f (i+2)) k := by
    intro k hk
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [slots,slots]
      exact Nat.add_le_add (ih (by omega)) (point _ (by omega) hk)
  have s := shifted (paid z K f) K
  have eq : slots (paid z K f) (K+2) = slots (paid z K f) K := by
    rw [slots,slots]
    simp [paid,show ¬ K+1 ≤ K by omega,show ¬ K+1+1 ≤ K by omega]
  rw [eq] at s
  have := sub K (by omega)
  omega

def deadWeight (z : Nat) (f : Nat → Nat) (e : Nat) :=
  if (2^e*z)%9 = 1 then f e else 0

private theorem splitCost (z : Nat) (f : Nat → Nat) (k : Nat) :
    slots (deadWeight z f) k ≤ slots (excess z f) k + 3*deadCount z k := by
  unfold deadCount
  induction k with
  | zero => simp [slots]
  | succ k ih =>
    rw [slots,slots,count]
    unfold deadWeight excess at *
    split <;> omega

/- Each listed row is one live vertex. The tree identities used in
   aggregate are one incoming edge per non-root vertex and that the
   sum of the run counts over live children excludes only the root. -/
structure Row where
  z : Nat
  unit : z%3 ≠ 0
  A : Nat
  B : Nat
  K : Nat
  pos : 1 ≤ K
  band : Band A B K
  f : Nat → Nat
  childBand : ∀ e, 1 ≤ e → e ≤ K → admissible z e → Band (2^e*A) (3*B) (f e)

def sumRows (f : Row → Nat) : List Row → Nat
  | [] => 0
  | x :: xs => f x + sumRows f xs

def E (rs : List Row) := sumRows (fun x => degree x.z x.K) rs
def D (rs : List Row) := sumRows (fun x => deadCount x.z x.K) rs
def W (rs : List Row) := sumRows Row.K rs
def V (rs : List Row) := sumRows (fun x => slots (paid x.z x.K x.f) x.K) rs
def H (rs : List Row) := sumRows (fun x => slots (deadWeight x.z x.f) x.K) rs
def M (rs : List Row) := W rs + H rs

theorem rowCounts (rs : List Row) :
    rs.length ≤ W rs ∧ W rs ≤ 2*E rs + rs.length ∧ 2*D rs ≤ E rs + rs.length ∧
    H rs ≤ V rs + 3*D rs := by
  unfold W E D H V
  induction rs with
  | nil => simp [sumRows]
  | cons x xs ih =>
    simp only [sumRows,List.length_cons]
    have p := x.pos
    have d := degreeBound x.z x.unit x.K
    have c := deadBound x.z x.unit x.K
    have b := localCost x.band x.childBand
    have s := splitCost x.z x.f x.K
    omega

theorem aggregate (rs : List Row)
    (edges : E rs + 1 = rs.length + D rs) (parts : V rs ≤ W rs) :
    D rs ≤ 2*rs.length ∧ rs.length ≤ M rs ∧ M rs ≤ 20*rs.length := by
  have := rowCounts rs
  unfold M
  omega

/- A common denominator t scales the local sum of rejected weights
   after division by y. All row coordinates can then be natural numbers. -/
theorem scaledRow (x : Row) (t q e : Nat) (lo : x.K < e) (hi : e ≤ x.K+2)
    (value : q*(2^e*x.A) = 4*x.B*t) : t ≤ 2*q ∧ q ≤ 2*t := by
  obtain ⟨le,ge⟩ := frontBounds x.band lo hi
  have pos : 0 < 2^e*x.A := by
    have := x.band
    unfold Band at this
    omega
  have l := Nat.mul_le_mul_right t le
  have r := Nat.mul_le_mul_right t ge
  rw [Nat.mul_assoc 8, Nat.mul_comm (2^e*x.A) t] at l
  rw [Nat.mul_assoc 4, Nat.mul_assoc 2, Nat.mul_comm (2^e*x.A) t] at r
  rw [Nat.mul_assoc 4] at value
  constructor
  · by_cases h : t ≤ 2*q
    · exact h
    · have h' := Nat.mul_lt_mul_of_pos_right (show 2*q < t by omega) pos
      rw [Nat.mul_assoc 2] at h'
      omega
  · by_cases h : q ≤ 2*t
    · exact h
    · have h' := Nat.mul_lt_mul_of_pos_right (show 2*t < q by omega) pos
      rw [Nat.mul_assoc 2] at h'
      omega

theorem ratio (rs : List Row) (t : Nat) (q : Row → Nat)
    (edges : E rs + 1 = rs.length + D rs) (parts : V rs ≤ W rs)
    (value : ∀ x : Row, x ∈ rs → ∃ e, x.K < e ∧ e ≤ x.K+2 ∧
                    q x*(2^e*x.A) = 4*x.B*t) :
    sumRows q rs ≤ 2*(M rs*t) ∧ M rs*t ≤ 40*sumRows q rs := by
  have total : ∀ ys : List Row, (∀ x, x ∈ ys → x ∈ rs) →
        ys.length*t ≤ 2*sumRows q ys ∧ sumRows q ys ≤ 2*(ys.length*t) := by
    intro ys sub
    induction ys with
    | nil => simp [sumRows]
    | cons x ys ih =>
      obtain ⟨e,l,h,v⟩ := value x (sub _ (by simp))
      have b := scaledRow x t (q x) e l h v
      have hh := ih (fun z hz => sub z (by simp [hz]))
      rw [List.length_cons,Nat.succ_mul,sumRows]
      omega
  have y := total rs (fun _ x => x)
  obtain ⟨_,l,h⟩ := aggregate rs edges parts
  have s := Nat.mul_le_mul_right t l
  have a := Nat.mul_le_mul_right t h
  rw [Nat.mul_assoc 20] at a
  omega

#print axioms deadTest
#print axioms sibling
#print axioms shortDead
#print axioms siblingCost
#print axioms charge
#print axioms degreeBound
#print axioms deadBound
#print axioms firstRejected
#print axioms frontBounds
#print axioms localCost
#print axioms rowCounts
#print axioms aggregate
#print axioms scaledRow
#print axioms ratio
end Front
