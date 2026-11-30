import PEqualNP.Research.L_meta_8101.L_meta_8101_FourSecantOwners
namespace Cached8101
open SixCore (core coreMem)

def NoCommon (K : Candidate) (f : V → OperandId 20) (c : Bool) (p : V) : Prop :=
  ∀ q : V, ¬ ∀ y ∈ vertices K.A K.B (f p), color y = !c → plane.Adj q y

theorem meetUnionBound (D X : Finset V) (cap : ∀ a ∈ X, (near a ∩ D).card ≤ 4) :
    (D ∩ X.biUnion near).card ≤ X.card * 4 := by
  classical
  have sub : D ∩ X.biUnion near ⊆ X.biUnion (fun a => near a ∩ D) := by
    intro q hq
    obtain ⟨qd,h⟩ := Finset.mem_inter.mp hq
    obtain ⟨a,ax,qa⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨a,ax,Finset.mem_inter.mpr ⟨qa,qd⟩⟩
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul X _ 4 cap)

theorem twoFourLines {D X : Finset V} (width : X.card ≤ 2) (big : 8 ≤ (D ∩ X.biUnion near).card)
    (cap : ∀ a ∈ X, (near a ∩ D).card ≤ 4) :
    ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ (near a ∩ D).card = 4 ∧ (near b ∩ D).card = 4 ∧
      Disjoint (near a ∩ D) (near b ∩ D) := by
  classical
  have bound := meetUnionBound D X cap
  have two : X.card = 2 := by omega
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp two
  have ha : a ∈ ({a,b} : Finset V) := by simp
  have hb : b ∈ ({a,b} : Finset V) := by simp
  refine ⟨a,ha,b,hb,ab,?_⟩
  have eq : D ∩ ({a,b} : Finset V).biUnion near = (near a ∩ D) ∪ (near b ∩ D) := by
    ext q
    simp only [Finset.mem_inter,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_union]
    aesop
  rw [eq] at big
  have tot := Finset.card_union_add_card_inter (near a ∩ D) (near b ∩ D)
  have ac := cap a ha
  have bc := cap b hb
  refine ⟨by omega,by omega,Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))⟩

/-- Of the four points of a disjoint four-secant, at least two must occur in
a's operand, since only two opposite owners can instead take a as a client. -/
theorem noncollinearBackup (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c a b p}
    (ha : a ∈ core K.A K.B (!c) \ tagged f (!c))
    (ac : (near a ∩ core K.A K.B c).card = 4) (bc : (near b ∩ core K.A K.B c).card = 4)
    (disj : Disjoint (near a ∩ core K.A K.B c) (near b ∩ core K.A K.B c))
    (pd : p ∈ core K.A K.B c) (hit : p ∈ vertices K.A K.B (f a)) (pb : p ∉ near b) :
    NoCommon K f (!c) a := by
  classical
  let D := core K.A K.B c
  let B := near b ∩ D
  let A := vertices K.A K.B (f a)
  have exc : (B \ A).card ≤ 2 := by
    apply twoReverseClients K ho (Finset.mem_sdiff.mp ha).1 (c := c)
    · intro q hq
      exact mem_sameColor.mpr (coreMem.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2).1
    · intro q hq
      obtain ⟨qb,out⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨_,qd⟩ := Finset.mem_inter.mp qb
      have qa : q ∉ near a := fun h => Finset.disjoint_left.mp disj (Finset.mem_inter.mpr ⟨h,qd⟩) qb
      have sub : near a ∩ D ⊆ near a ∩ D.erase q := by
        intro z hz
        obtain ⟨za,zd⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨za,Finset.mem_erase.mpr ⟨fun e => qa (e ▸ za),zd⟩⟩
      have needed : 4 ≤ (near a ∩ D.erase q).card := ac ▸ Finset.card_le_card sub
      exact ⟨out,(forcedClientOrOwner K ho pref four qd needed).resolve_left out⟩
  have sum := Finset.card_sdiff_add_card_inter B A
  change B.card = 4 at bc
  have two : 2 ≤ (B ∩ A).card := by omega
  intro q all
  have reach {v} (vd : v ∈ D) (va : v ∈ A) : v ∈ near q :=
    near_mem.mpr (all v va (by simpa using (coreMem.mp vd).1))
  have bq : b ≠ q := fun e => pb (e ▸ reach pd hit)
  have sub : B ∩ A ⊆ near b ∩ near q := by
    intro v hv
    obtain ⟨vb,va⟩ := Finset.mem_inter.mp hv
    obtain ⟨nb,vd⟩ := Finset.mem_inter.mp vb
    exact Finset.mem_inter.mpr ⟨nb,reach vd va⟩
  have lim := (Finset.card_le_card sub).trans (commonSmall b q bq)
  omega

theorem forceNoncollinearOpposite (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c p} (pd : p ∈ core K.A K.B c)
    {X : Finset V} (hx : X ⊆ core K.A K.B (!c) \ tagged f (!c))
    (width : X.card ≤ 2) (attends : ∀ a ∈ X, p ∈ vertices K.A K.B (f a))
    (out : p ∉ X.biUnion near) (big : 8 ≤ (core K.A K.B c ∩ X.biUnion near).card) :
    ∃ a ∈ core K.A K.B (!c), NoCommon K f (!c) a := by
  obtain ⟨a,ax,b,bx,_,ac,bc,sep⟩ := twoFourLines width big
    (fun a _ => corePencilsAtMostFour K ho pref four c a)
  refine ⟨a,(Finset.mem_sdiff.mp (hx ax)).1,noncollinearBackup K ho pref four (hx ax)
    ac bc sep pd (attends a ax) (fun pb => out (Finset.mem_biUnion.mpr ⟨b,bx,pb⟩))⟩

end Cached8101
#print axioms Cached8101.forceNoncollinearOpposite
