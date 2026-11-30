import PEqualNP.Research.L_meta_8101.L_meta_8101_P8BuildProfile
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ElevenUnital
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 650000
theorem sparseCol (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=11) :
    ∀m∈core K.A K.B (!c),degree (core K.A K.B c) m≤2 := by
  have ap : core K.A K.B c⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : core K.A K.B (!c)⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  rcases elevenShape ap bp a b e with ok|⟨p,one⟩
  · exact ok
  · exact (unitalElevenImpossible K ho pref a b e p one).elim

theorem splitShore {T A : Finset V} (ta : T⊆A) (D : Finset V) :
    edges (A \ T) D+edges T D=edges A D := by
  rw [symmetric (A \ T) D,symmetric T D,symmetric A D]
  exact Finset.sum_sdiff ta
theorem twoPerCol {A Z : Finset V} (cap : ∀m∈Z,degree A m≤2) : edges A Z≤Z.card*2 := by
  have s:=Finset.sum_le_sum (s:=Z) cap
  rw [Finset.sum_const,smul_eq_mul] at s
  exact s

theorem sixSparseImpossible (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=11) (k : (paired f).card=6) : False := by
  classical
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  let T:=tagged f c; let M:=tagged f (!c)
  let U:=A \ T; let Z:=B \ M
  have ta : T⊆A:=taggedInCore ho pref _
  have mb : M⊆B:=taggedInCore ho pref _
  have tc : T.card=6:=(taggedCount ho _).trans k
  have mc : M.card=6:=(taggedCount ho _).trans k
  change A.card=9 at a; change B.card=9 at b; change edges A B=11 at e
  have rev : edges B A=11:=(symmetric _ _).trans e
  have col : ∀m∈B,degree A m≤2:=sparseCol K ho pref a b e
  have row := sparseCol K ho pref (c:=!c) b (by simpa only [Bool.not_not] using a) (by simpa only [Bool.not_not] using rev)
  simp only [Bool.not_not] at row
  have small:=sparseLiveLabels K ho pref (c:=c) b a rev row
  have small' := sparseLiveLabels K ho pref (c:=!c) (by simpa only [Bool.not_not] using a) b
    (by simpa only [Bool.not_not] using e) (by simpa only [Bool.not_not] using col)
  have lc : (liveLabels K f c).card≤2 := by omega
  have ld : (liveLabels K f (!c)).card≤2 := by omega
  obtain ⟨D⟩:=actualBoard K ho pref c lc
  obtain ⟨F⟩:=actualBoard K ho pref (!c) ld
  simp only [Bool.not_not] at F
  have p:=D.profile tc a row col
  have q:=F.profile mc b col row
  change Profile (edges T M) (edges T Z) (edges U M) (edges U Z) at p
  change Profile (edges M T) (edges M U) (edges Z T) (edges Z U) at q
  rw [symmetric M T,symmetric M U,symmetric Z T,symmetric Z U] at q
  have zz : Z.card=3 := by have h:=Finset.card_sdiff_add_card_eq_card mb; change Z.card+M.card=B.card at h; omega
  have uu : U.card=3 := by have h:=Finset.card_sdiff_add_card_eq_card ta; change U.card+T.card=A.card at h; omega
  have ca:=twoPerCol (A:=A) (Z:=Z) (fun m hm => col m (Finset.sdiff_subset hm))
  have cb:=twoPerCol (A:=B) (Z:=U) (fun q hq => row q (Finset.sdiff_subset hq))
  rw [zz] at ca; rw [uu,symmetric B U] at cb
  have s0 : edges U Z+edges T Z=edges A Z:=splitShore ta _
  have s1 : edges U M+edges T M=edges A M:=splitShore ta _
  have s2 : edges A Z+edges A M=edges A B:=Finset.sum_sdiff mb
  have s3 : edges U Z+edges U M=edges U B:=Finset.sum_sdiff mb
  have zero:=jointZero p q (by omega) (by omega) (by omega)
  obtain ⟨C⟩:=tagsChart K ho c
  have noArc (i) (hi : i∈T) (j) (hj : j∈T) (arc : C.arc i j) : False := by
    have positive : 0<degree T (C.m j):=Finset.card_pos.mpr ⟨C.p i,Finset.mem_filter.mpr ⟨C.taggedP i hi,arc⟩⟩
    have bound : degree T (C.m j)≤edges T M:=Finset.single_le_sum (fun x _ => Nat.zero_le (degree T x)) (C.taggedM j hj)
    omega
  obtain ⟨S,ss,n,hit⟩:=C.demands K ho pref (L:=T) (R:=∅) (Finset.Subset.refl _) (Finset.empty_subset _)
    (fun i im j jm h => noArc i im j jm h.2.1) (by simp)
  have sub : S⊆liveLabels K f c ∪ unpairedCoreSigns K f c := by
    intro s sm
    rcases Finset.mem_union.mp (ss sm) with fr|other
    · obtain ⟨i,im,mem⟩:=(hit s sm).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨fr,fun h => Finset.disjoint_left.mp h mem (ta (C.taggedP i im))⟩)
    · exact Finset.mem_union_right _ other
  have num:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have un : (unpairedCoreSigns K f c).card≤(unpairedVertices K f c).card:=Finset.card_image_le
  have u:=unpairedSize K ho pref c
  change _+_=B.card at u
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.sixSparseImpossible

