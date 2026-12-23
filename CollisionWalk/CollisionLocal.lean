import CollisionWalk.Collision

/-! Two consequences of the collision walk. The first characterizes local
payment by the one-letter bound. The second lets all requests share a
single random sample, when a step simply scores the current state. -/
open Finset
namespace Green27.Walk
variable {Ω D : Type*} [Fintype Ω]

/-- The one-letter test is sufficient, provided the local maxima exist.
This includes every nonempty finite menu of labelled moves. -/
theorem pays_iff_one (π : Law Ω) (R : Rule Ω) (q : ℝ)
    (maxima : ∀ v : Ω → ℝ, ∃ w : Ω → ℝ, (∀ x, ∃ y r, R x y r ∧ w x = r + v y) ∧
      ∀ x y r, R x y r → r + v y ≤ w x) :
    Pays π R q ↔ ∀ l u : Ω → ℝ, ∃ x y r, R x y r ∧
      (∑ i, π.p i * l i) + q + (∑ i, π.p i * u i) ≤ l x + r + u y := by
  constructor
  · intro h l u
    obtain ⟨x,y,b,hp,he⟩ := collisionWalk π (fun _ : Unit => R) (fun _ => q) [()]
      (fun _ _ => h) l u
    cases hp with
    | cons e t =>
      cases t
      exact ⟨_,_,_,e,by simpa using he⟩
  · intro h v
    obtain ⟨w,hw,hm⟩ := maxima v
    obtain ⟨x,y,r,hr,he⟩ := h (fun x => -w x) v
    simp only [mul_neg, sum_neg_distrib] at he
    exact ⟨w,hw,by linarith [hm x y r hr]⟩

/-- The states are complete samples. A request can claim its score only
at that sample. The walk therefore pays for many hits simultaneously. -/
theorem simultaneous (π : Law Ω) (S : Finset D) (f : D → Ω → ℝ) (q : D → ℝ)
    (h : ∀ d ∈ S, q d ≤ ∑ x, π.p x * f d x) :
    ∃ x, ∑ d ∈ S, q d ≤ ∑ d ∈ S, f d x := by
  classical
  have enumerate (T : Finset D) :
      ∃ ds : List D, (∀ d ∈ ds, d ∈ T) ∧ ∀ g : D → ℝ, (ds.map g).sum = ∑ d ∈ T, g d := by
    induction T using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert d T hd ih =>
      obtain ⟨ds,hm,hs⟩ := ih
      refine ⟨d::ds,?_,fun g => by simp [hd,hs]⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact mem_insert_self ..
      exact mem_insert_of_mem (hm e he)
  obtain ⟨ds,hm,hs⟩ := enumerate S
  let R : D → Rule Ω := fun d x y r => x = y ∧ r = f d x
  have pay : ∀ d ∈ ds, Pays π (R d) (q d) := by
    intro d hd v
    refine ⟨fun x => f d x + v x,fun x => ⟨x,_,⟨rfl,rfl⟩,rfl⟩,?_⟩
    simp only [mul_add,sum_add_distrib]
    exact add_le_add_left (h d (hm d hd)) _
  have score {ls x y b} (p : Route R ls x y b) : b = (ls.map fun d => f d x).sum := by
    induction p with
    | nil => simp
    | cons e _ ih =>
      obtain ⟨rfl,rfl⟩ := e
      simp only [List.map_cons,List.sum_cons,ih]
  obtain ⟨x,y,b,p,hb⟩ := collisionWalk π R q ds pay (fun _ => 0) (fun _ => 0)
  exact ⟨x,by simpa [score p,hs] using hb⟩

end Green27.Walk
