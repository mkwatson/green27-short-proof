import CollisionWalk.Flow

/-! Exact moves admit an additive residual with digits one and two. -/

open Finset
namespace Green27.Walk

noncomputable section

variable {G Ω : Type*} [AddCommGroup G] [Fintype Ω]

private def move (S : Ω → G) (d : G) (x y : Ω) (r : ℝ) : Prop :=
  (y=x ∧ r=0) ∨ (S y-S x=d ∧ r=1) ∨ (S x-S y=d ∧ r=0)

private theorem move_pays {π : Law Ω} {S : Ω → G} {d : G} {ρ : ℝ}
    (f : Flow π S ({0}:Set G) d ρ) : Pays π (move S d) ρ := by
  let W := Ω ⊕ (Bool × Ω × Ω)
  let w : W → ℝ := Sum.elim
    (fun x => π.p x - ((∑ y, f.b x y) + ∑ y, f.b y x))
    (fun t => f.b t.2.1 t.2.2)
  let s : W → Ω := Sum.elim id (fun t => if t.1 then t.2.1 else t.2.2)
  let t : W → Ω := Sum.elim id (fun t => if t.1 then t.2.2 else t.2.1)
  let r : W → ℝ := Sum.elim (fun _ => 0) (fun t => if t.1 then 1 else 0)
  have out (v : Ω → ℝ) :
      ∑ x, ∑ y, f.b x y * v x = ∑ x, (∑ y, f.b x y) * v x := by
    simp only [sum_mul]
  have inc (v : Ω → ℝ) :
      ∑ x, ∑ y, f.b x y * v y = ∑ x, (∑ y, f.b y x) * v x := by
    rw [sum_comm]
    simp only [sum_mul]
  apply pays_of_transport π _ ρ w s t r
  · intro j
    cases j with
    | inl x => exact sub_nonneg.mpr (f.cap x)
    | inr e => exact f.nonneg _ _
  · intro v
    simp only [W,w,s,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,id_eq,Fintype.sum_prod_type,
      Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    rw [inc v,out v]
    simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
    ring
  · intro v
    simp only [W,w,t,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,id_eq,Fintype.sum_prod_type,
      Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    rw [inc v,out v]
    simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
    ring
  · intro j h
    rcases j with x | ⟨side,x,y⟩
    · exact Or.inl ⟨rfl,rfl⟩
    have eq : S y-S x = d :=
      (sub_eq_zero.mp (Set.mem_singleton_iff.mp (f.support x y h))).symm
    cases side
    · exact Or.inr (Or.inr ⟨eq,rfl⟩)
    · exact Or.inr (Or.inl ⟨eq,rfl⟩)
  · simpa only [W,w,r,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
      Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, mul_zero, mul_one, sum_const_zero, zero_add, add_zero] using f.mass

private theorem Route.residual {S : Ω → G} {ds : List G} {x y : Ω} {r : ℝ}
    (route : Route (move S) ds x y r) :
    ∃ a b : List G, a ⊆ ds ∧ b ⊆ ds ∧
      r + a.length + b.length = ds.length ∧ ds.sum = S y-S x+a.sum+2 • b.sum := by
  induction route with
  | nil x => exact ⟨[],[],by simp⟩
  | @cons d ds x y z r q step route ih =>
    obtain ⟨a,b,ha,hb,ct,eq⟩ := ih
    have subA : a ⊆ d::ds := fun x hx => List.mem_cons_of_mem _ (ha hx)
    have subB : b ⊆ d::ds := fun x hx => List.mem_cons_of_mem _ (hb hx)
    rcases step with ⟨rfl,rfl⟩ | ⟨edge,rfl⟩ | ⟨edge,rfl⟩
    · refine ⟨d::a,b,List.cons_subset_cons _ ha,subB,?_,?_⟩
      · simp only [zero_add,List.length_cons,Nat.cast_add,Nat.cast_one]; linarith
      · simp only [List.sum_cons,eq]; abel
    · refine ⟨a,b,subA,subB,?_,?_⟩
      · simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith
      · simp only [List.sum_cons,eq,← edge]; abel
    · refine ⟨a,d::b,subA,List.cons_subset_cons _ hb,?_,?_⟩
      · simp only [zero_add,List.length_cons,Nat.cast_add,Nat.cast_one]; linarith
      · simp only [List.sum_cons,eq,← edge,two_nsmul]; abel

theorem exact_moves (π : Law Ω) (S : Ω → G) (ds : List G) (ρ : ℝ)
    (rule : ∀ d ∈ ds, Nonempty (Flow π S ({0}:Set G) d ρ)) :
    ∃ x y : Ω, ∃ a b : List G, a ⊆ ds ∧ b ⊆ ds ∧
      (a.length:ℝ) + b.length ≤ (1-ρ)*ds.length ∧
      ds.sum = S y-S x+a.sum+2 • b.sum := by
  have total : (ds.map (fun _ => ρ)).sum = (ds.length:ℝ)*ρ := by
    clear rule
    induction ds with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
      ring
  obtain ⟨x,y,r,path,score⟩ := collisionWalk π (move S) (fun _ => ρ) ds
    (fun d hd => (rule d hd).elim move_pays) (fun _ => 0) (fun _ => 0)
  simp only [mul_zero,sum_const_zero,zero_add,add_zero,total] at score
  obtain ⟨a,b,ha,hb,ct,eq⟩ := path.residual
  exact ⟨x,y,a,b,ha,hb,by linarith [ct,score],eq⟩

end
end Green27.Walk

namespace Green27.Walk

open scoped Pointwise
variable {G Ω : Type*} [AddCommGroup G] [DecidableEq G] [Fintype Ω]

private def value (L : List (List G)) : G :=
  L.foldr (fun xs a => xs.sum + 2 • a) 0

private def size (L : List (List G)) : ℕ := (L.map List.length).sum

private def digits (T : Finset G) : ℕ → Finset G
  | 0 => {0}
  | j+1 => T + ((digits T j).image (2 • ·))

private def costs (T : Finset G) : ℕ → Finset G
  | 0 => {0}
  | j+1 => costs T j + digits (T-T) (j+1)

private theorem digit_card (T : Finset G) (j : ℕ) : (digits T j).card ≤ T.card^j := by
  induction j with
  | zero => simp [digits]
  | succ j ih =>
    calc
      _ ≤ T.card * (digits T j).card := card_add_le.trans (Nat.mul_le_mul_left _ card_image_le)
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

private theorem cost_card (T : Finset G) (j : ℕ) : (costs T j).card ≤ T.card^(j*(j+1)) := by
  induction j with
  | zero => simp [costs]
  | succ j ih =>
    have d := (digit_card (T-T) (j+1)).trans
      (Nat.pow_le_pow_left (show (T-T).card ≤ T.card^2 by simpa [sq] using card_sub_le) _)
    exact card_add_le.trans ((Nat.mul_le_mul ih d).trans_eq (by rw [←pow_mul,←pow_add]; congr 1; ring))

private theorem reduce (π : Law Ω) (S : Ω → G) (D T : Finset G) (ρ : ℝ)
    (hS : ∀ x, S x ∈ T) (rule : ∀ d ∈ D, Nonempty (Flow π S ({0}:Set G) d ρ))
    (L : List (List G)) (hL : ∀ x ∈ L, ∀ d ∈ x, d ∈ D) :
    ∃ Q : List (List G), Q.length = L.length+1 ∧ (∀ x ∈ Q, ∀ d ∈ x, d ∈ D) ∧
      (size Q:ℝ) ≤ (1-ρ)*size L ∧ ∃ e ∈ digits (T-T) L.length, value L = e + value Q := by
  induction L with
  | nil => exact ⟨[[]],by simp [size,digits,value]⟩
  | cons xs L ih =>
    rw [List.forall_mem_cons] at hL
    obtain ⟨Q,ql,qm,qs,e,he,eq⟩ := ih hL.2
    obtain ⟨x,y,one,two,h1,h2,ct,val⟩ :=
      exact_moves π S xs ρ (fun d hd => rule d (hL.1 d hd))
    cases Q with
    | nil => simp at ql
    | cons q Q =>
      rw [List.forall_mem_cons] at qm
      refine ⟨one::(two++q)::Q,?_,?_,?_,S y-S x+2 • e,?_,?_⟩
      · simp only [List.length_cons] at ql ⊢; omega
      · simp only [List.forall_mem_cons, List.mem_append, or_imp, forall_and]
        exact ⟨fun d hd => hL.1 d (h1 hd),⟨fun d hd => hL.1 d (h2 hd),qm.1⟩,qm.2⟩
      · simp only [size,List.map_cons,List.sum_cons,List.length_append,Nat.cast_add] at qs ⊢
        rw [mul_add]
        linarith [ct,qs]
      · exact add_mem_add (sub_mem_sub (hS y) (hS x)) (mem_image_of_mem _ he)
      · change xs.sum+2 • value L =
          (S y-S x+2 • e)+(one.sum+2 • ((two++q).sum+2 • value Q))
        rw [List.sum_append, val, eq]
        change _ = _
        simp only [value,List.foldr_cons,two_nsmul]
        abel

private theorem iterated (π : Law Ω) (S : Ω → G) (D T : Finset G) (ρ : ℝ) (hρ : ρ ≤ 1)
    (hS : ∀ x, S x ∈ T) (rule : ∀ d ∈ D, Nonempty (Flow π S ({0}:Set G) d ρ))
    (xs : List G) (hx : ∀ d ∈ xs, d ∈ D) (j : ℕ) :
    ∃ Q : List (List G), Q.length = j+1 ∧ (∀ x ∈ Q, ∀ d ∈ x, d ∈ D) ∧
      (size Q:ℝ) ≤ (1-ρ)^j*xs.length ∧ ∃ e ∈ costs T j, xs.sum = e + value Q := by
  induction j with
  | zero => exact ⟨[xs],by simpa [size,costs,value] using hx⟩
  | succ j ih =>
    obtain ⟨Q,ql,qm,qs,e,he,eq⟩ := ih
    obtain ⟨Q',ql',qm',qs',f,hf,eq'⟩ := reduce π S D T ρ hS rule Q qm
    rw [ql] at ql' hf
    refine ⟨Q',ql',qm',?_,e+f,add_mem_add he hf,?_⟩
    · exact qs'.trans ((mul_le_mul_of_nonneg_left qs (sub_nonneg.mpr hρ)).trans_eq
        (by rw [pow_succ',mul_assoc]))
    · rw [eq,eq',add_assoc]

private theorem sum_of_list (T : Finset G) {xs : List G} (h : ∀ x ∈ xs, x ∈ T) :
    xs.sum ∈ xs.length • T := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.length_cons,succ_nsmul,List.sum_cons,add_comm x]
    exact add_mem_add (ih h.2) h.1

private theorem residual_mem {D : Finset G} (zero : 0 ∈ D) (Q : List (List G)) (m : ℕ)
    (qm : ∀ xs ∈ Q, ∀ d ∈ xs, d ∈ D) (bound : size Q ≤ m) :
    value Q ∈ digits (m • D) Q.length := by
  induction Q with
  | nil => simp [value,digits]
  | cons xs Q ih =>
    rw [List.forall_mem_cons] at qm
    have ct : xs.length + size Q ≤ m := bound
    exact add_mem_add (nsmul_subset_nsmul_right zero (by omega : xs.length ≤ m)
      (sum_of_list D qm.1)) (mem_image_of_mem _ (ih qm.2 (by omega)))

/-- Iterate exact moves on each occupied digit, keeping only the endpoints and
the remaining requests. -/
theorem exact_cover (π : Law Ω) (S : Ω → G) (D T : Finset G) (ρ : ℝ)
    (hρ : ρ ≤ 1) (zero : 0 ∈ D) (hS : ∀ x, S x ∈ T)
    (rule : ∀ d ∈ D.erase 0, Nonempty (Flow π S ({0}:Set G) d ρ))
    (n m j : ℕ) (budget : (1-ρ)^j*n < (m:ℝ)+1) :
    ∃ W : Finset G, n • D ⊆ W ∧
      W.card ≤ T.card^(j*(j+1)) * (m • D).card^(j+1) := by
  refine ⟨costs T j + digits (m • D) (j+1),?_,card_add_le.trans
    (Nat.mul_le_mul (cost_card T j) (digit_card _ _))⟩
  intro a ha
  obtain ⟨f,hf⟩ := mem_nsmul.mp ha
  let xs : List G := (List.ofFn (fun i => (f i).val)).filter (· ≠ 0)
  have length : xs.length ≤ n := (List.length_filter_le _ _).trans (by simp)
  have mem : ∀ d ∈ xs, d ∈ D.erase 0 := by
    intro d hd
    obtain ⟨u,neq⟩ := List.mem_filter.mp hd
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
    exact mem_erase.mpr ⟨of_decide_eq_true neq,(f i).property⟩
  have hx : xs.sum = a := by
    have unchanged (as : List G) : (as.filter (fun d => decide (d ≠ 0))).sum = as.sum := by
      induction as with
      | nil => rfl
      | cons a as ih => by_cases e : a = 0 <;> simp_all
    exact (unchanged _).trans hf
  obtain ⟨Q,len,memQ,ct,e,he,eq⟩ := iterated π S (D.erase 0) T ρ hρ hS rule xs mem j
  have le : size Q ≤ m := by
    have h := ct.trans_lt ((mul_le_mul_of_nonneg_left (by exact_mod_cast length)
      (pow_nonneg (sub_nonneg.mpr hρ) _)).trans_lt budget)
    have hn : size Q < m+1 := by exact_mod_cast h
    omega
  have fit := residual_mem zero Q m (fun x hx y hy => mem_of_mem_erase (memQ x hx y hy)) le
  rw [len] at fit
  rw [← hx,eq]
  exact add_mem_add he fit

end Green27.Walk
