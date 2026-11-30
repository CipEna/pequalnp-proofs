import PEqualNP.Research.L_meta_8101.L_meta_8101_UsableBackupOwners
import PEqualNP.Research.L_meta_8101.L_meta_8101_UnpairedPencils
namespace Cached8101
open SixCore (core coreMem taggedInCore onlyThreeMeet)

/-- A tagged vertex has its paired operand and at most two other usable
owners. An omission can use a backup only if its operand omits that vertex. -/
theorem taggedUsable (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c p} (hp : p ∈ tagged f c) :
    ∃ m ∈ tagged f (!c), f m = f p ∧
      ∃ X ⊆ core K.A K.B (!c) \ tagged f (!c), X.card ≤ 2 ∧
        (∀ w ∈ X, p ∈ vertices K.A K.B (f w)) ∧
        ∀ q ∈ (core K.A K.B c).erase p, q ∈ near m ∨
          ∃ w ∈ X, q ∈ near w ∧ q ∉ vertices K.A K.B (f w) := by
  obtain ⟨m,mc,mp,_⟩ := tagPartner ho hp
  have mt : m ∈ tagged f (!c) := Finset.mem_filter.mpr
    ⟨mem_sameColor.mpr mc,mp ▸ (Finset.mem_filter.mp hp).2⟩
  obtain ⟨X,hx,cap,attends,omits⟩ := usableBackupOwners K ho pref four (taggedInCore ho pref c hp)
  refine ⟨m,mt,mp,X,hx,cap,attends,?_⟩
  intro q hq
  exact (omits q hq).imp_left fun h => near_mem.mpr (h m (mp ▸ (ho m).1) mc).symm

/-- Four points of a pencil after omission force its line into the triple. -/
theorem forcePencil {D X : Finset V} {a p m : V}
    (cap : X.card ≤ 2) (different : a ≠ m)
    (covers : ∀ q ∈ D.erase p, q ∈ near m ∨ ∃ w ∈ X, q ∈ near w)
    (four : 4 ≤ (near a ∩ D.erase p).card) : a ∈ X := by
  classical
  by_contra absent
  have small := Finset.card_insert_le m X
  have b := onlyThreeMeet (X := insert m X) (l := a) (by simp [different,absent]) (by omega)
  have sub : near a ∩ D.erase p ⊆ near a ∩ (insert m X).biUnion near := by
    intro q hq
    obtain ⟨qa,qd⟩ := Finset.mem_inter.mp hq
    refine Finset.mem_inter.mpr ⟨qa,?_⟩
    rcases covers q qd with qm | ⟨w,wx,qw⟩
    · exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_insert_self _ _,qm⟩
    · exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem wx,qw⟩
  have := Finset.card_le_card sub
  omega

theorem fourAfterOmit {a p : V} {D : Finset V} (full : near a ⊆ D) :
    4 ≤ (near a ∩ D.erase p).card := by
  have sub : (near a).erase p ⊆ near a ∩ D.erase p := by
    intro q hq
    obtain ⟨qp,qa⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_inter.mpr ⟨qa,Finset.mem_erase.mpr ⟨qp,full qa⟩⟩
  have b := Finset.card_le_card sub
  rw [Finset.card_erase_eq_ite, nearFive] at b
  split at b <;> omega

theorem twoFullImpossible (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c a b}
    (ua : a ∉ tagged f (!c)) (ub : b ∉ tagged f (!c)) (ab : a ≠ b)
    (fa : near a ⊆ core K.A K.B c) (fb : near b ⊆ core K.A K.B c) : False := by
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
    have ax := forcePencil (a := a) (m := m) cap (fun e => ua (e ▸ mt)) covers (fourAfterOmit fa)
    have bx := forcePencil (a := b) (m := m) cap (fun e => ub (e ▸ mt)) covers (fourAfterOmit fb)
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
#print axioms Cached8101.twoFullImpossible
