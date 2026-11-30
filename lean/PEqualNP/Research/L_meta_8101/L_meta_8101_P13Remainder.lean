import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ExteriorGeometry
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1400000

theorem richShorePositive {A B:Finset V} {c r} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) (rm:r∈B) (rich:2<degree A r):
    ∀l∈B,0<degree A l:=by
  have bound:∀d:Fin 6,admissibleDegree 10 10 15 d.val=true → d.val≤3:=by decide
  have dr:=bound ⟨degree A r,Nat.lt_succ_of_le (maxDegree _ _)⟩ (by simpa only [aa,bb,e] using selectedDegree ap bp rm)
  have reduced:edges A (B.erase r)+degree A r=edges A B:=Finset.sum_erase_add _ _ rm
  have sz:=Finset.card_erase_add_one rm
  change degree A r≤3 at dr
  have deg:degree A r=3:=by omega
  have small:=tenAgainstNine (B:=B.erase r) ap ((Finset.erase_subset _ _).trans bp) aa (by omega) (by omega)
  intro l lm
  by_cases eq:l=r
  · simpa [eq,deg]
  · rcases small.1 l (Finset.mem_erase.mpr ⟨eq,lm⟩) with h|h <;> omega

theorem flatDegrees {X Y:Finset V} (nz:∀y∈Y,0<degree X y) (total:edges X Y=Y.card) :
    ∀y∈Y,degree X y=1:=by
  intro y ym
  have cur:=nz y ym
  have sm:=Finset.sum_le_sum (s:=Y.erase y) (fun v vm=>show 1≤degree X v from nz v (Finset.mem_erase.mp vm).2)
  change (∑_v∈Y.erase y,1)≤∑v∈Y.erase y,degree X v at sm
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at sm
  have cut: (∑v∈Y.erase y,degree X v)+degree X y=edges X Y:=Finset.sum_erase_add _ _ ym
  have sz:=Finset.card_erase_add_one ym
  omega

theorem residualPos {A B P L:Finset V} {c q y} (lb:L⊆B)
    (nz:∀p∈A,0<degree B p) (yrem:y∈B\L) (qy:q∈near y)
    (parts:A\P=insert q (A∩exterior L c)):
    ∀p∈A\P,0<degree (B\L) p:=by
  intro p pm
  have all:=nz p (Finset.mem_sdiff.mp pm).1
  rw [parts] at pm
  rcases Finset.mem_insert.mp pm with rfl|other
  · exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨yrem,near_mem.mpr (near_mem.mp qy).symm⟩⟩
  · have zero:degree L p=0:=(Finset.mem_filter.mp (Finset.mem_inter.mp other).2).2
    have spl:=splitShore lb ({p}:Finset V)
    change edges (B\L) {p}+edges L {p}=edges B {p} at spl
    simp only [edges,Finset.sum_singleton] at spl
    omega

/-- Removing the six vertices of any selected six-cycle leaves a perfect
matching between the seven remaining points and seven remaining lines. -/
theorem TriangleFrame.squareMatching {c P L A B} (F:TriangleFrame c P L) (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (pa:P⊆A) (lb:L⊆B) (aa:A.card=10) (bb:B.card=10) (e:edges A B=15):
    (∀p∈A\P,degree (B\L) p=1) ∧ (∀l∈B\L,degree (A\P) l=1):=by
  classical
  obtain ⟨le,y,ym,py,sy,sz⟩:=F.squareSlice ap bp pa lb aa bb e
  have ap':A⊆sameColor (!(!c)):=by simpa only [Bool.not_not] using ap
  obtain ⟨re,q,qm,lq,sq,su⟩:=F.flip.squareSlice bp ap' lb pa bb aa ((symmetric B A).trans e)
  have six:edges P L=6:=by unfold edges;rw [Finset.sum_congr rfl F.twoL,Finset.sum_const,smul_eq_mul,F.sizeL]
  have sp:=splitShore pa B;have sp':=splitShore pa L
  have s:=Finset.sum_sdiff (f:=degree (A\P)) lb
  change edges (A\P) (B\L)+edges (A\P) L=edges (A\P) B at s
  have rem:edges (A\P) (B\L)=7:=by rw [symmetric L A] at re;omega
  have contact:=F.exteriorContact (mem_sameColor.mp (ap (Finset.mem_sdiff.mp qm).1)) (mem_sameColor.mp (bp (Finset.mem_sdiff.mp ym).1))
    (Finset.mem_sdiff.mp qm).2 (Finset.mem_sdiff.mp ym).2 lq py (U:=A∩TriangleFrame.outP L c) (Z:=B∩exterior P c) Finset.inter_subset_right Finset.inter_subset_right su sz (by change edges (insert q (A∩exterior L (!c))) (insert y (B∩exterior P c))≤7;rw [←sq,←sy];exact rem.le)
  have hot {c' X Y H N} (G:TriangleFrame c' H N) (xc:X⊆sameColor c') (yc:Y⊆sameColor (!c')) (hx:H⊆X) (ny:N⊆Y)
      (xx:X.card=10) (yy:Y.card=10) (ed:edges X Y=15) : ∃p∈H,2<degree Y p:=by
    by_contra! iso
    have h:=G.isolationCost xc yc hx ny iso yy.ge
    omega
  obtain ⟨p,pm,dp⟩:=hot F ap bp pa lb aa bb e
  obtain ⟨l,lm,dl⟩:=hot F.flip bp ap' lb pa bb aa ((symmetric B A).trans e)
  have rp:=residualPos lb (richShorePositive bp ap' bb aa ((symmetric B A).trans e) (pa pm) dp) ym contact sq
  have rl:=residualPos pa (richShorePositive ap bp aa bb e (lb lm) dl) qm (near_mem.mpr (near_mem.mp contact).symm) sy
  have cp:=Finset.card_sdiff_add_card_eq_card pa
  have cl:=Finset.card_sdiff_add_card_eq_card lb
  have a3:=F.sizeP
  have b3:=F.sizeL
  exact ⟨flatDegrees rp (by rw [symmetric];omega),flatDegrees rl (by omega)⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.TriangleFrame.squareMatching

