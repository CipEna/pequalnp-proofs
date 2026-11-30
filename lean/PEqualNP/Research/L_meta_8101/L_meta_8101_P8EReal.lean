import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ECharts
namespace Cached8101.Cross.Eight
open SixCore (core coreMem taggedInCore)
open Cached8101.CutEight (N)
attribute [local irreducible] core near vertices
set_option maxHeartbeats 750000
theorem realFrame (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9) (k : (paired f).card=8) :
    Nonempty (Frame K f c) := by
  classical
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  have us:=unpairedSize K ho pref c
  have vs:=unpairedSize K ho pref (!c)
  simp only [Bool.not_not] at vs
  obtain ⟨p0,px⟩:=Finset.card_eq_one.mp (show (unpairedVertices K f (!c)).card=1 by omega)
  obtain ⟨m0,mx⟩:=Finset.card_eq_one.mp (show (unpairedVertices K f c).card=1 by omega)
  have ps : A \ tagged f c={p0}:=by simpa only [unpairedVertices,Bool.not_not] using px
  have ms : B \ tagged f (!c)={m0}:=mx
  have pa : p0∈A \ tagged f c:=ps ▸ Finset.mem_singleton_self _
  have mb : m0∈B \ tagged f (!c):=ms ▸ Finset.mem_singleton_self _
  let E : N ≃ ↥A := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using a)).symm
  let root : ↥A := ⟨p0,(Finset.mem_sdiff.mp pa).1⟩
  let Q:=(Equiv.swap (8:N) (E.symm root)).trans E
  let p : N↪V:=⟨fun i => (Q i).val,fun _ _ h => Q.injective (Subtype.ext h)⟩
  have p8 : p 8=p0:=by change (E (Equiv.swap 8 (E.symm root) 8)).val=p0; rw [Equiv.swap_apply_left,Equiv.apply_symm_apply]
  have pt (i) (ne : i≠8) : p i∈tagged f c := by
    by_contra no
    have mem : p i∈A \ tagged f c:=Finset.mem_sdiff.mpr ⟨(Q i).property,no⟩
    exact ne (p.injective ((Finset.mem_singleton.mp (ps ▸ mem)).trans p8.symm))
  have ex (i : N) : ∃y, (i=8 → y=m0) ∧ (i≠8 → y∈tagged f (!c) ∧ f y=f (p i)) := by
    by_cases ne : i=8
    · exact ⟨m0,fun _ => rfl,fun n => (n ne).elim⟩
    · obtain ⟨m,mc,mp,_⟩:=tagPartner ho (pt i ne)
      exact ⟨m,fun eq => (ne eq).elim,fun _ => ⟨Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,mp ▸ (Finset.mem_filter.mp (pt i ne)).2⟩,mp⟩⟩
  choose m hm using ex
  have inj : Function.Injective m := by
    intro i j eq
    by_cases iz : i=8
    · by_contra diff
      have jz : j≠8:=fun z => diff (iz.trans z.symm)
      have mt:=(hm j).2 jz
      rw [←eq,(hm i).1 iz] at mt
      exact (Finset.mem_sdiff.mp mb).2 mt.1
    · by_cases jz : j=8
      · have mt:=(hm i).2 iz
        rw [eq,(hm j).1 jz] at mt
        exact ((Finset.mem_sdiff.mp mb).2 mt.1).elim
      · have pc (v) : color (p v)=c:=(coreMem.mp (Q v).property).1
        exact p.injective (sameOwnerInjective ho ((pc i).trans (pc j).symm)
          (((hm i).2 iz).2.symm.trans ((congrArg f eq).trans ((hm j).2 jz).2)))
  refine ⟨⟨p,⟨m,inj⟩,fun i => (Q i).property,?_,pt,fun i ne => ((hm i).2 ne).1,fun i ne => ((hm i).2 ne).2,?_,?_⟩⟩
  · intro i
    by_cases iz : i=8
    · change m i∈B; rw [(hm i).1 iz]; exact (Finset.mem_sdiff.mp mb).1
    · exact taggedInCore ho pref _ ((hm i).2 iz).1
  · rw [p8]; exact px
  · change unpairedVertices K f c={m 8}; rw [(hm 8).1 rfl]; exact mx
end Cached8101.Cross.Eight
#print axioms Cached8101.Cross.Eight.realFrame

