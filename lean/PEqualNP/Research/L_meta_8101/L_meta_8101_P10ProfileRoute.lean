import PEqualNP.Research.L_meta_8101.L_meta_8101_P10WidePalette
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted (omissions omissionPencil doubleOmitCap tightTagCannotOwnUnused)
attribute [local irreducible] core near vertices pureSigns omissions
set_option maxHeartbeats 850000
noncomputable def labelsAll (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  freeFor K f c ∪ unpairedCoreSigns K f c
noncomputable def fringe (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  core K.A K.B c \ tagged f c
noncomputable def fringeHeld (K : Candidate) (f : V→OperandId 20) (c : Bool) (s : OperandId 20) :=
  fringe K f c ∩ vertices K.A K.B s

def ProfileRoute (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  {D : Packing (tagged f c) (tagged f (!c)) (labelsAll K f c) //
    (∀p∈tagged f c,p∈vertices K.A K.B (D.label p)) ∧
    (∀p∈tagged f c,f (D.mate p)=f p) ∧
    (∀p∈tagged f c,∀q∈sector K c (D.label p),q≠p → q∈near (D.mate p))}
namespace ProfileRoute
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} (R : ProfileRoute K f c)
abbrev toPacking := R.val
abbrev holds := R.property.1
abbrev same := R.property.2.1
abbrev localize := R.property.2.2
end ProfileRoute
theorem getProfile (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (c) : Nonempty (ProfileRoute K f c) := by
  classical
  let T:=tagged f c
  have take (p : V) : ∃s m,p∈T → s∈labelsAll K f c ∧ p∈vertices K.A K.B s ∧ m∈tagged f (!c) ∧
      f m=f p ∧ ∀q∈sector K c s,q≠p → q∈near m := by
    by_cases pt : p∈T
    · obtain ⟨s,sm,ps,m,eq,inc⟩:=tagBackupWitness K ho pref pt
      obtain ⟨b,bc,bo,_⟩:=tagPartner ho pt
      have mt : b∈tagged f (!c):=Finset.mem_filter.mpr ⟨mem_sameColor.mpr bc,bo ▸ (Finset.mem_filter.mp pt).2⟩
      refine ⟨s,b,fun _ => ⟨sm,(Finset.mem_inter.mp ps).1,mt,bo,?_⟩⟩
      intro q qs qp
      have hit:=inc q (Finset.mem_erase.mpr ⟨qp,qs⟩)
      have different:=colorsDiffer (near_mem.mp hit)
      have mc : color m=(!c):=boolOpposite (fun e => different (e.symm.trans (mem_sameColor.mp (Finset.mem_inter.mp qs).2).symm))
      have eqb:=sameOwnerInjective ho (mc.trans bc.symm) (eq.trans bo.symm)
      exact eqb ▸ hit
    · exact ⟨(0,false),p,fun h => (pt h).elim⟩
  choose lab mate h using take
  refine ⟨⟨⟨lab,mate,fun p pt => (h p pt).1,fun p pt => (h p pt).2.2.1,?_,?_⟩,
    fun p pt => (h p pt).2.1,fun p pt => (h p pt).2.2.2.1,fun p pt => (h p pt).2.2.2.2⟩⟩
  · intro p pt q qt eq
    exact sameOwnerInjective ho ((mem_sameColor.mp (Finset.mem_filter.mp pt).1).trans (mem_sameColor.mp (Finset.mem_filter.mp qt).1).symm)
      ((h p pt).2.2.2.1.symm.trans ((congrArg f eq).trans (h q qt).2.2.2.1))
  · intro p pt q qt eq ne
    exact (h p pt).2.2.2.2 q (Finset.mem_inter.mpr ⟨eq ▸ (h q qt).2.1,(Finset.mem_filter.mp qt).1⟩) ne
end Cached8101.Cross
