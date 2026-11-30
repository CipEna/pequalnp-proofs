import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchedSixRules
namespace Cached8101.M6
theorem list4 {P : Fin 4 → Prop} (h : ∃ r, P r) : P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  obtain ⟨r,ok⟩ := h
  fin_cases r <;> tauto

theorem edgeCut {m : Model} (h : Rules m) (d p) (r a b c : Fin 4) (w x y z : Fin 6)
    (cols : ∀ t : Fin 4, t=r ∨ t=a ∨ t=b ∨ t=c)
    (size : (Finset.univ \ ({w,x,y,z} : Finset (Fin 6))).card ≤ 2) :
    ¬m.closed (!d) 0 ∨ ¬m.closed (!d) 1 ∨ ¬m.closed (!d) 2 ∨ ¬m.closed (!d) 3 ∨
    m.mem d p a ∨ m.mem d p b ∨ m.mem d p c ∨ adj m d p w ∨ adj m d p x ∨ adj m d p y ∨ adj m d p z := by
  classical
  by_contra! all
  obtain ⟨c0,c1,c2,c3,na,nb,nc,nw,nx,ny,nz⟩ := all
  have big := h.exterior d p r (fun t => by fin_cases t <;> assumption) (fun t ht => by
    rcases cols t with e|e|e|e
    · exact e
    · exact (na (e ▸ ht)).elim
    · exact (nb (e ▸ ht)).elim
    · exact (nc (e ▸ ht)).elim)
  have sub : neighbors m d p ⊆ Finset.univ \ ({w,x,y,z} : Finset (Fin 6)) := by
    intro t ht
    have near : adj m d p t := (Finset.mem_filter.mp ht).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro inside
    simp only [Finset.mem_insert,Finset.mem_singleton] at inside
    rcases inside with e|e|e|e
    · exact nw (e ▸ near)
    · exact nx (e ▸ near)
    · exact ny (e ▸ near)
    · exact nz (e ▸ near)
  have bound := (Finset.card_le_card sub).trans size
  omega
end Cached8101.M6

