import PEqualNP.Research.L_meta_8101.L_meta_8101_P8PaletteTotals
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ReciprocalCost
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 650000
theorem recordSeparation {A T B M} {p q : ProfileSeven.Score}
    (s : Palette.Record A T B M p) (t : Palette.Record B M A T q) :
    p.z+q.d≤edges T M := by
  let X:=clearOf T (B \ M)
  let Y:=clearOf M (A \ T)
  have xm : X⊆T:=Finset.sdiff_subset
  have ym : Y⊆M:=Finset.sdiff_subset
  have d : q.d≤edges (T \ X) Y:=t.d.trans (symmetric Y (T \ X)).le
  have d':=d.trans (edgesMono (Finset.Subset.refl _) ym)
  have l : p.z≤edges X M:=s.z
  have h:=splitShore xm M
  omega

theorem sevenSparseImpossible (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=11) (k : (paired f).card=7) : False := by
  classical
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  let T:=tagged f c; let M:=tagged f (!c)
  let U:=A \ T; let Z:=B \ M
  have ta : T⊆A:=taggedInCore ho pref _
  have mb : M⊆B:=taggedInCore ho pref _
  have tc : T.card=7:=(taggedCount ho _).trans k
  have mc : M.card=7:=(taggedCount ho _).trans k
  change A.card=9 at a; change B.card=9 at b; change edges A B=11 at e
  have rev : edges B A=11:=(symmetric _ _).trans e
  have col : ∀m∈B,degree A m≤2:=sparseCol K ho pref a b e
  have row := sparseCol K ho pref (c:=!c) b (by simpa only [Bool.not_not] using a) (by simpa only [Bool.not_not] using rev)
  simp only [Bool.not_not] at row
  have small:=sparseLiveLabels K ho pref (c:=c) b a rev row
  have small' := sparseLiveLabels K ho pref (c:=!c) (by simpa only [Bool.not_not] using a) b
    (by simpa only [Bool.not_not] using e) (by simpa only [Bool.not_not] using col)
  have lc : (liveLabels K f c).card≤3:=by omega
  have ld : (liveLabels K f (!c)).card≤3:=by omega
  obtain ⟨D⟩:=actualPalette (n:=3) (by decide) K ho pref c lc
  obtain ⟨F⟩:=actualPalette (n:=3) (by decide) K ho pref (!c) ld
  simp only [Bool.not_not] at F
  have zz : Z.card=2 := by have h:=Finset.card_sdiff_add_card_eq_card mb; change Z.card+M.card=B.card at h; omega
  have uu : U.card=2 := by have h:=Finset.card_sdiff_add_card_eq_card ta; change U.card+T.card=A.card at h; omega
  have ca:=twoPerCol (A:=A) (Z:=Z) (fun m hm => col m (Finset.sdiff_subset hm))
  have cb:=twoPerCol (A:=B) (Z:=U) (fun q hq => row q (Finset.sdiff_subset hq))
  rw [zz] at ca; rw [uu,symmetric B U] at cb
  obtain ⟨p,pm,L⟩:=D.sevenData tc uu row col e.le ca cb
  obtain ⟨q,qm,R⟩:=F.sevenData mc zz col row rev.le ((symmetric B U).le.trans cb) ((symmetric Z A).le.trans ca)
  change Palette.Record A T B M p at L
  change Palette.Record B M A T q at R
  have x1 : q.y≤edges T Z:=R.y.trans (symmetric Z T).le
  have y1 : q.x≤edges U M:=R.x.trans (symmetric M U).le
  have w1 : q.w≤edges U Z:=R.w.trans (symmetric Z U).le
  have z0:=recordSeparation L R
  have z1:=(recordSeparation R L).trans (symmetric M T).le
  have s0 : edges U Z+edges T Z=edges A Z:=splitShore ta _
  have s1 : edges U M+edges T M=edges A M:=splitShore ta _
  have s2 : edges A Z+edges A M=edges A B:=Finset.sum_sdiff mb
  have s3 : edges U Z+edges U M=edges U B:=Finset.sum_sdiff mb
  obtain ⟨C⟩:=tagsChart K ho c
  have un:=unpairedSize K ho pref c
  change _+_=B.card at un
  have arcs:=C.reciprocalCost K ho pref
  change 2*T.card≤edges T M+2*((liveLabels K f c).card+_) at arcs
  have low : 4≤edges T M:=by omega
  exact ProfileSeven.impossible (z:=edges T M) (x:=edges T Z) (y:=edges U M) (w:=edges U Z) pm qm low z0 z1 L.x x1 L.y y1 L.w w1 (by omega) (by omega) (by omega)
end Cached8101.Cross
#print axioms Cached8101.Cross.sevenSparseImpossible

