import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenInPlane

namespace Cached8101.SevenCore

open SixCore (NoSingle)

structure Indexed {n} (A B : Fin n → Finset V) (f : V → OperandId n) (e : Embedding) : Prop where
  matched : ∀ i, f (e.point (first i)) = f (e.line (first i))
  full : ∀ v, NoSingle A B v ↔ (∃ i, e.point i = v) ∨ (∃ i, e.line i = v)

theorem labelledModel {A B : Fin 20 → Finset V} (hr : RepresentsCovers A B)
    {f : V → OperandId 20} (ho : ∀ v, Owns A B v (f v)) (pref : PrefersSingles A B f)
    (four : (paired f).card = 4) (e : Embedding) (ix : Indexed A B f e) : ∃ m : Model, QueryConditions m := by
  classical
  let U := ownerSides f true ∪ ownerSides f false
  have count : U.card + (paired f).card = 42 := by
    simpa [U,paired,ownerCount ho] using Finset.card_union_add_card_inter (ownerSides f true) (ownerSides f false)
  have ft : Fintype.card (OperandId 20) = 40 := by decide
  have space : U.card + 2 = Fintype.card (OperandId 20) := by omega
  have out {s : OperandId 20} (h : ∀ v, f v ≠ s) : s ∉ U := by
    intro hs
    rcases Finset.mem_union.mp hs with hh | hh <;>
      obtain ⟨v,_,vE⟩ := Finset.mem_image.mp hh <;> exact h v vE
  have fallback {v : V} (hn : NoSingle A B v) : ∃ s ∉ U, v ∈ vertices A B s ∧
      vertices A B s ⊆ sameColor (color v) := by
    obtain ⟨s,hit,pure,un⟩ := unusedPure hr ho hn
    exact ⟨s,out un,hit,pure⟩
  have pNo (i : Fin 7) : NoSingle A B (e.point i) := (ix.full _).mpr (.inl ⟨i,rfl⟩)
  have lNo (i : Fin 7) : NoSingle A B (e.line i) := (ix.full _).mpr (.inr ⟨i,rfl⟩)
  obtain ⟨j,hj,jp,pureP⟩ := fallback (pNo 0)
  obtain ⟨k,hk,kl,pureL⟩ := fallback (lNo 0)
  have pcop (v : Fin 7) : e.point v ∉ vertices A B k := by
    intro hh
    have h := mem_sameColor.mp (pureL hh)
    simp [e.cp,e.cl] at h
  have lcop (v : Fin 7) : e.line v ∉ vertices A B j := by
    intro hh
    have h := mem_sameColor.mp (pureP hh)
    simp [e.cp,e.cl] at h
  have jk : j ≠ k := fun eq => pcop 0 (eq ▸ jp)
  have outside := outsideTwo space hj hk jk
  have ps (v : Fin 7) : e.point v ∈ vertices A B j := by
    obtain ⟨s,hout,hit,_⟩ := fallback (pNo v)
    rcases outside s hout with rfl | rfl
    · exact hit
    · exact (pcop v hit).elim
  have ls (v : Fin 7) : e.line v ∈ vertices A B k := by
    obtain ⟨s,hout,hit,_⟩ := fallback (lNo v)
    rcases outside s hout with rfl | rfl
    · exact (lcop v hit).elim
    · exact hit
  let pc (i : Fin 3) (v : Fin 7) := e.point v ∈ vertices A B (f (e.line (last i)))
  let lc (i : Fin 3) (v : Fin 7) := e.line v ∈ vertices A B (f (e.point (last i)))
  refine ⟨bare e pc lc,patternGivesQueries hr e pc lc ?_⟩
  intro s touch
  by_cases hU : s ∈ U
  swap
  · rcases outside s hU with rfl|rfl
    · refine ⟨10,?_⟩
      intro d v
      cases d <;> simp [Embedding.vertex,side,ps,lcop]
    · refine ⟨11,?_⟩
      intro d v
      cases d <;> simp [Embedding.vertex,side,ls,pcop]
  have owned : ∃ v, f v = s := by
    rcases Finset.mem_union.mp hU with h|h <;>
      obtain ⟨v,_,ev⟩ := Finset.mem_image.mp h <;> exact ⟨v,ev⟩
  obtain ⟨v,rfl⟩ := owned
  have nons : NoSingle A B v := by
    intro has
    obtain ⟨d,w,hw⟩ := touch
    rw [pref v has,Finset.mem_singleton] at hw
    cases d
    · change e.point w = v at hw
      exact pNo w (hw ▸ has)
    · change e.line w = v at hw
      exact lNo w (hw ▸ has)
  have across (p l : Fin 7) : e.point p ≠ e.line l := fun eq =>
    Bool.noConfusion ((e.cp p).symm.trans ((congrArg color eq).trans (e.cl l)))
  have tag (i : Fin 4) : vertices A B (f (e.point (first i))) = {e.point (first i),e.line (first i)} :=
    pairShape (ho _) ((ix.matched i) ▸ ho (e.line (first i))) (by simp [e.cp,e.cl])
  have tagCase (i : Fin 4) : ∃ s : Fin 12, ∀ d w,
      e.vertex d w ∈ vertices A B (f (e.point (first i))) ↔ side (bare e pc lc) s d w := by
    refine ⟨i.castLE (by decide),?_⟩
    intro d w
    have table : side (bare e pc lc) (i.castLE (by decide : 4 ≤ 12)) d w ↔ w = first i := by
      fin_cases i <;> cases d <;> constructor
      all_goals first | exact (fun hh => Fin.ext hh) | exact (fun hh => congrArg Fin.val hh)
    rw [tag,table,Finset.mem_insert,Finset.mem_singleton]
    cases d
    · change (e.point w = e.point (first i) ∨ e.point w = e.line (first i)) ↔ _
      simp [across]
    · change (e.line w = e.point (first i) ∨ e.line w = e.line (first i)) ↔ _
      simp [fun p l => (across p l).symm]
  have onlyOwn (a b : V) (h : color a = color b) : a ∈ vertices A B (f b) ↔ a = b :=
    ⟨fun h' => (ho b).2 a h' h,fun e' => e' ▸ (ho b).1⟩
  have pCase (i : Fin 3) : ∃ s : Fin 12, ∀ d w,
      e.vertex d w ∈ vertices A B (f (e.point (last i))) ↔ side (bare e pc lc) s d w := by
    refine ⟨⟨4+i.val,by omega⟩,?_⟩
    intro d w
    cases d
    · change e.point w ∈ vertices A B (f (e.point _)) ↔ _
      rw [onlyOwn _ _ (by simp [e.cp]),e.point.injective.eq_iff]
      fin_cases i <;> simp [side,last,Fin.ext_iff]
    · fin_cases i <;> rfl
  have lCase (i : Fin 3) : ∃ s : Fin 12, ∀ d w,
      e.vertex d w ∈ vertices A B (f (e.line (last i))) ↔ side (bare e pc lc) s d w := by
    refine ⟨⟨7+i.val,by omega⟩,?_⟩
    intro d w
    cases d
    · fin_cases i <;> rfl
    · change e.line w ∈ vertices A B (f (e.line _)) ↔ _
      rw [onlyOwn _ _ (by simp [e.cl]),e.line.injective.eq_iff]
      fin_cases i <;> simp [side,last,Fin.ext_iff]
  have splitIndex (i : Fin 7) : (∃ k, first k = i) ∨ (∃ k, last k = i) := by
    by_cases h : i.val < 4
    · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
    · exact Or.inr ⟨⟨i.val-4,by omega⟩,Fin.ext (by change 4 + (i.val - 4) = i.val; omega)⟩
  rcases (ix.full v).mp nons with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rcases splitIndex i with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact tagCase a
    · exact pCase a
  · rcases splitIndex i with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact (ix.matched a) ▸ tagCase a
    · exact lCase a

end Cached8101.SevenCore

#print axioms Cached8101.SevenCore.labelledModel
