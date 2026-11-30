import PEqualNP.Research.L_meta_8101.L_meta_8101_TwoFourSecants
namespace Cached8101
open SixCore (core coreMem taggedInCore)

theorem forceDisjointFour {D X : Finset V} {a b p m : V}
    (am : a ≠ m) (bm : b ≠ m)
    (ac : (near a ∩ D).card = 4) (bc : (near b ∩ D).card = 4)
    (disj : Disjoint (near a ∩ D) (near b ∩ D))
    (width : X.card ≤ 2) (cover : ∀ q ∈ D.erase p, q ∈ near m ∨ ∃ w ∈ X, q ∈ near w) :
    a ∈ X := by
  classical
  have forbid {z : V} (zc : (near z ∩ D).card = 4) (pmiss : p ∉ near z ∩ D) :
      4 ≤ (near z ∩ D.erase p).card := by
    have sub : near z ∩ D ⊆ near z ∩ D.erase p := by
      intro q hq
      obtain ⟨qz,qd⟩ := Finset.mem_inter.mp hq
      exact Finset.mem_inter.mpr ⟨qz,Finset.mem_erase.mpr ⟨fun e => pmiss (e ▸ hq),qd⟩⟩
    exact zc ▸ Finset.card_le_card sub
  by_cases pa : p ∈ near a ∩ D
  · have pb : p ∉ near b ∩ D := fun h => Finset.disjoint_left.mp disj pa h
    have bx := forcePencil (a := b) width bm cover (forbid bc pb)
    by_contra absent
    let Y := insert m (X.erase b)
    have out : a ∉ Y := by simp [Y,am,absent]
    have cap := Finset.card_insert_le m (X.erase b)
    have eb := Finset.card_erase_add_one bx
    have small : Y.card ≤ 2 := by dsimp [Y]; omega
    have left := Finset.card_erase_add_one pa
    have sub : (near a ∩ D).erase p ⊆ near a ∩ Y.biUnion near := by
      intro q hq
      obtain ⟨qp,h⟩ := Finset.mem_erase.mp hq
      obtain ⟨qa,qd⟩ := Finset.mem_inter.mp h
      refine Finset.mem_inter.mpr ⟨qa,?_⟩
      rcases cover q (Finset.mem_erase.mpr ⟨qp,qd⟩) with qm | ⟨w,wx,qw⟩
      · exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_insert_self _ _,qm⟩
      · have wb : w ≠ b := fun e => Finset.disjoint_left.mp disj h (Finset.mem_inter.mpr ⟨e ▸ qw,qd⟩)
        exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨wb,wx⟩),qw⟩
    have bound := (Finset.card_le_card sub).trans ((pencilMeets out).trans small)
    omega
  · exact forcePencil width am cover (forbid ac pa)

theorem noDisjointFourSecants (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c a b}
    (ua : a ∉ tagged f (!c)) (ub : b ∉ tagged f (!c)) (ab : a ≠ b)
    (ac : (near a ∩ core K.A K.B c).card = 4) (bc : (near b ∩ core K.A K.B c).card = 4)
    (sep : Disjoint (near a ∩ core K.A K.B c) (near b ∩ core K.A K.B c)) : False := by
  classical
  let T := tagged f c
  have tsize : T.card = 4 := (taggedCount ho c).trans four
  have spec {p : V} (pt : p ∈ T) :
      ∃ m ∈ tagged f (!c), f m = f p ∧
        p ∈ vertices K.A K.B (f a) ∧ p ∈ vertices K.A K.B (f b) ∧
        ∀ q ∈ (core K.A K.B c).erase p, q ∈ near m ∨
          (q ∉ vertices K.A K.B (f a) ∨ q ∉ vertices K.A K.B (f b)) := by
    obtain ⟨m,mt,mp,X,_,cap,attends,omits⟩ := taggedUsable K ho pref four pt
    have covers : ∀ q ∈ (core K.A K.B c).erase p, q ∈ near m ∨ ∃ w ∈ X, q ∈ near w := by
      intro q dq
      exact (omits q dq).imp_right fun ⟨w,wx,qw,_⟩ => ⟨w,wx,qw⟩
    have am : a ≠ m := fun e => ua (e ▸ mt)
    have bm : b ≠ m := fun e => ub (e ▸ mt)
    have ax := forceDisjointFour am bm ac bc sep cap covers
    have bx := forceDisjointFour bm am bc ac sep.symm cap covers
    have eq : ({a,b} : Finset V) = X := Finset.eq_of_subset_of_card_le (Finset.insert_subset ax (Finset.singleton_subset_iff.mpr bx))
      (by simpa [ab] using cap)
    refine ⟨m,mt,mp,attends a ax,attends b bx,?_⟩
    intro q hq
    rcases omits q hq with v | ⟨w,wx,_,avoid⟩
    · exact .inl v
    · rw [← eq] at wx
      simp only [Finset.mem_insert,Finset.mem_singleton] at wx
      rcases wx with rfl | rfl
      · exact .inr (.inl avoid)
      · exact .inr (.inr avoid)
  have dominates {p : V} (pt : p ∈ T) :
      ∃ m, f m = f p ∧ T.erase p ⊆ near m := by
    obtain ⟨m,_,mp,_,_,uses⟩ := spec pt
    refine ⟨m,mp,?_⟩
    intro q hq
    obtain ⟨qp,qt⟩ := Finset.mem_erase.mp hq
    obtain ⟨_,_,_,qa,qb,_⟩ := spec qt
    exact (uses q (Finset.mem_erase.mpr ⟨qp,taggedInCore ho pref c qt⟩)).resolve_right
      (fun h => h.elim (fun no => no qa) (fun no => no qb))
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨m,mp,pm⟩ := dominates hp
  obtain ⟨n,nq,qn⟩ := dominates hq
  have cp := mem_sameColor.mp (Finset.mem_filter.mp hp).1
  have cq := mem_sameColor.mp (Finset.mem_filter.mp hq).1
  have mn : m ≠ n := fun e => pq (sameOwnerInjective ho (cp.trans cq.symm)
    (mp.symm.trans ((congrArg f e).trans nq)))
  have sub : (T.erase p).erase q ⊆ near m ∩ near n := by
    intro t ht
    obtain ⟨tq,tm⟩ := Finset.mem_erase.mp ht
    exact Finset.mem_inter.mpr ⟨pm tm,qn (Finset.mem_erase.mpr ⟨tq,(Finset.mem_erase.mp tm).2⟩)⟩
  have small := (Finset.card_le_card sub).trans (commonSmall m n mn)
  have ep := Finset.card_erase_add_one hp
  have eq := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨pq.symm,hq⟩ : q ∈ T.erase p)
  omega

end Cached8101
#print axioms Cached8101.noDisjointFourSecants
