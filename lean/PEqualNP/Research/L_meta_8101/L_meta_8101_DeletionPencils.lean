import PEqualNP.Research.L_meta_8101.L_meta_8101_BroadCoreRows
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

def PencilCover (S : Finset V) (n : Nat) := ∃ X : Finset V, X.card ≤ n ∧ S ⊆ X.biUnion near

private theorem smallerCover {S : Finset V} {n : Nat} {a p : V} (C : PencilCover (S.erase p) (n+1))
    (wide : n+1 < (near a ∩ S.erase p).card) :
    PencilCover ((S.erase p) \ near a) n := by
  classical
  obtain ⟨X,xw,sub⟩ := C
  have ax : a ∈ X := by
    by_contra out
    have ix : near a ∩ S.erase p ⊆ near a ∩ X.biUnion near := Finset.inter_subset_inter Finset.Subset.rfl sub
    have b := (Finset.card_le_card ix).trans (pencilMeets out)
    omega
  have er := Finset.card_erase_add_one ax
  refine ⟨X.erase a,by omega,?_⟩
  intro q hq
  obtain ⟨qs,miss⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨w,wx,qw⟩ := Finset.mem_biUnion.mp (sub qs)
  exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ qw),wx⟩,qw⟩

private theorem dropLine {S : Finset V} {a : V} {n : Nat} (del : ∀ p ∈ S, PencilCover (S.erase p) (n+1))
    (wide : n+1 < (near a ∩ S).card) :
    (∀ p ∈ S \ near a, PencilCover ((S \ near a).erase p) n) ∧
    (n+2 < (near a ∩ S).card → PencilCover (S \ near a) n) := by
  classical
  constructor
  · intro p hp
    obtain ⟨ps,out⟩ := Finset.mem_sdiff.mp hp
    have ix : near a ∩ S ⊆ near a ∩ S.erase p := by
      intro q hq
      obtain ⟨qa,qs⟩ := Finset.mem_inter.mp hq
      exact Finset.mem_inter.mpr ⟨qa,Finset.mem_erase.mpr ⟨fun eq => out (eq ▸ qa),qs⟩⟩
    obtain ⟨X,w,sub⟩ := smallerCover (del p ps) (wide.trans_le (Finset.card_le_card ix))
    refine ⟨X,w,fun q hq => sub ?_⟩
    obtain ⟨qp,hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨qs,qa⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨qp,qs⟩,qa⟩
  · intro more
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (near a ∩ S).card by omega)
    obtain ⟨pa,ps⟩ := Finset.mem_inter.mp hp
    have sub : (near a ∩ S).erase p ⊆ near a ∩ S.erase p := by
      intro q hq
      obtain ⟨qp,hq⟩ := Finset.mem_erase.mp hq
      obtain ⟨qa,qs⟩ := Finset.mem_inter.mp hq
      exact Finset.mem_inter.mpr ⟨qa,Finset.mem_erase.mpr ⟨qp,qs⟩⟩
    have er := Finset.card_erase_add_one hp
    have le := Finset.card_le_card sub
    obtain ⟨X,w,b⟩ := smallerCover (del p ps) (a := a) (by omega)
    refine ⟨X,w,fun q hq => b ?_⟩
    obtain ⟨qs,qa⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun eq => qa (eq ▸ pa),qs⟩,qa⟩

private theorem insertCover {S : Finset V} {a : V} {n : Nat} (C : PencilCover (S \ near a) n) :
    PencilCover S (n+1) := by
  classical
  obtain ⟨X,xw,b⟩ := C
  refine ⟨insert a X,(Finset.card_insert_le _ _).trans (by omega),?_⟩
  intro p hp
  by_cases h : p ∈ near a
  · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_self _ _,h⟩
  · obtain ⟨y,hy,py⟩ := Finset.mem_biUnion.mp (b (Finset.mem_sdiff.mpr ⟨hp,h⟩))
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_of_mem hy,py⟩

private theorem wideLine {S : Finset V} {n : Nat} (nz : S.Nonempty) (big : n*n+1 < S.card)
    (del : ∀ p ∈ S, PencilCover (S.erase p) n) : ∃ a, n < (near a ∩ S).card := by
  classical
  obtain ⟨p,hp⟩ := nz
  obtain ⟨X,width,covers⟩ := del p hp
  by_contra! no
  have sub : S.erase p ⊆ S ∩ X.biUnion near := fun q hq => Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hq).2,covers hq⟩
  have b := (Finset.card_le_card sub).trans ((meetUnionCap S X n (fun l _ => no l)).trans (Nat.mul_le_mul_right n width))
  have er := Finset.card_erase_add_one hp
  omega

theorem oneAfterDeletion {S : Finset V} (four : 4 ≤ S.card) (del : ∀ p ∈ S, PencilCover (S.erase p) 1) :
    PencilCover S 1 := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨X,w,sub⟩ := del p hp
  have er := Finset.card_erase_add_one hp
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (S.erase p).card by omega)
  obtain ⟨a,ax,_⟩ := Finset.mem_biUnion.mp (sub hq)
  have sa : S.erase p ⊆ near a := by
    intro q h
    obtain ⟨b,bx,qb⟩ := Finset.mem_biUnion.mp (sub h)
    exact (Finset.card_le_one.mp w b bx a ax) ▸ qb
  have ix : S.erase p ⊆ near a ∩ S := fun q h => Finset.mem_inter.mpr ⟨sa h,(Finset.mem_erase.mp h).2⟩
  have le := Finset.card_le_card ix
  apply insertCover (a := a) (n := 0)
  exact (dropLine (a := a) (n := 0) del (by omega)).2 (by omega)

theorem twoAfterDeletion {S : Finset V} (seven : 7 ≤ S.card) (del : ∀ p ∈ S, PencilCover (S.erase p) 2) :
    PencilCover S 2 := by
  obtain ⟨a,wide⟩ := wideLine (n := 2) (Finset.card_pos.mp (by omega)) (by omega) del
  obtain ⟨smaller,done⟩ := dropLine (n := 1) (a := a) del wide
  apply insertCover (a := a) (n := 1)
  by_cases long : 3 < (near a ∩ S).card
  · exact done long
  · have count := Finset.card_sdiff_add_card_inter S (near a)
    rw [Finset.inter_comm S] at count
    exact oneAfterDeletion (by omega) smaller

/-- Eleven points cannot form a minimal obstruction to covering by three lines. -/
theorem threeAfterDeletion {S : Finset V} (eleven : 11 ≤ S.card) (del : ∀ p ∈ S, PencilCover (S.erase p) 3) :
    PencilCover S 3 := by
  obtain ⟨a,wide⟩ := wideLine (n := 3) (Finset.card_pos.mp (by omega)) (by omega) del
  obtain ⟨smaller,done⟩ := dropLine (n := 2) (a := a) del wide
  apply insertCover (a := a) (n := 2)
  by_cases long : 4 < (near a ∩ S).card
  · exact done long
  · have count := Finset.card_sdiff_add_card_inter S (near a)
    rw [Finset.inter_comm S] at count
    exact twoAfterDeletion (by omega) smaller

theorem threeAtMostTen {D X : Finset V} (cap : ∀ y, (near y ∩ D).card ≤ 4)
    (pair : ∀ Z : Finset V, Z.card ≤ 2 → (D ∩ Z.biUnion near).card ≤ 7) (three : X.card ≤ 3) :
    (D ∩ X.biUnion near).card ≤ 10 := by
  classical
  by_cases all : ∀ y ∈ X, (near y ∩ D).card ≤ 3
  · exact (meetUnionCap D X 3 all).trans (by omega)
  push Not at all
  obtain ⟨a,ax,a4⟩ := all
  let Z := X.erase a
  have er := Finset.card_erase_add_one ax
  have width : Z.card ≤ 2 := by dsimp only [Z]; omega
  let U := D ∩ Z.biUnion near
  let L := near a ∩ D
  have bound := pair Z width
  have u7 : U.card ≤ 7 := bound
  have l4 : L.card ≤ 4 := cap a
  have sub : D ∩ X.biUnion near ⊆ L ∪ U := by
    intro p hp
    obtain ⟨pd,hp⟩ := Finset.mem_inter.mp hp
    obtain ⟨w,wx,pw⟩ := Finset.mem_biUnion.mp hp
    by_cases eq : w = a
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨eq ▸ pw,pd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨pd,Finset.mem_biUnion.mpr ⟨w,Finset.mem_erase.mpr ⟨eq,wx⟩,pw⟩⟩)
  have le := Finset.card_le_card sub
  by_contra! big
  have un := Finset.card_union_add_card_inter L U
  have empty : (L ∩ U).card = 0 := by omega
  have all3 (y) (yz : y ∈ Z) : (near y ∩ D).card ≤ 3 := by
    let W : Finset V := {a,y}
    have w2 : W.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have b := pair W w2
    let M := near y ∩ D
    have cover : L ∪ M ⊆ D ∩ W.biUnion near := by
      intro p hp
      rcases Finset.mem_union.mp hp with left|right
      · obtain ⟨pa,pd⟩ := Finset.mem_inter.mp left
        exact Finset.mem_inter.mpr ⟨pd,Finset.mem_biUnion.mpr ⟨a,by simp [W],pa⟩⟩
      · obtain ⟨py,pd⟩ := Finset.mem_inter.mp right
        exact Finset.mem_inter.mpr ⟨pd,Finset.mem_biUnion.mpr ⟨y,by simp [W],py⟩⟩
    have z : M ⊆ U := fun p hp => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).2,Finset.mem_biUnion.mpr ⟨y,yz,(Finset.mem_inter.mp hp).1⟩⟩
    have ni := Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl z : L ∩ M ⊆ L ∩ U)
    have m := (Finset.card_le_card cover).trans b
    have eq := Finset.card_union_add_card_inter L M
    change M.card ≤ 3
    omega
  have zcap : U.card ≤ Z.card*3 := meetUnionCap D Z 3 all3
  omega

theorem cleanTen {D : Finset V} (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (sub : D ⊆ core K.A K.B c) (om : ∀ p ∈ D, Row K f c D p)
    (tags : 4 ≤ (D ∩ tagged f c).card) : D.card ≤ 10 := by
  by_contra! big
  have erased (p) (hp : p ∈ D) : PencilCover (D.erase p) 3 := by
    obtain ⟨X,_,width,_,uses⟩ := om p hp
    obtain ⟨y,hy,diff⟩ := otherOnOwned ho (sub hp)
    have yc := boolOpposite (Ne.symm diff)
    refine ⟨insert y X,(Finset.card_insert_le _ _).trans (by omega),?_⟩
    intro q hq
    rcases uses q hq with own|⟨w,wx,qw,_⟩
    · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (own y hy yc).symm⟩
    · exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem wx,qw⟩
  obtain ⟨X,w,cover⟩ := threeAfterDeletion big erased
  have inc : D ⊆ D ∩ X.biUnion near := fun q hq => Finset.mem_inter.mpr ⟨hq,cover hq⟩
  have b := threeAtMostTen (corePencilsAtMostFour K ho pref c sub om tags)
    (fun Z zw => nineArbitraryPair K ho pref sub om tags (by omega) zw) w
  have le := Finset.card_le_card inc
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.threeAfterDeletion
#print axioms Cached8101.Restricted.cleanTen
