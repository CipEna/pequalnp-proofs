import PEqualNP.Research.L_meta_8101.L_meta_8101_P7FourFinite
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TrimSigns
namespace Cached8101.FullSix
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near tagged
structure Codes (K : Candidate) (f : V→OperandId 20) (c : Bool) where
  fr : SmallFrame K f c
  s : TrimSix.Singles K f c fr
  chosen : Finset V
  subset : chosen ⊆ core K.A K.B c \ tagged f c
  covers : ∀p∈core K.A K.B (!c),∀u∈core K.A K.B c \ tagged f c,p∈vertices K.A K.B (f u) → u∈chosen
  w : Fin 4 ≃ ↥chosen
variable {K : Candidate} {f : V→OperandId 20} {c} (C : Codes K f c)
def aux (i : Fin 2) : A := ⟨4+i.val,by omega⟩
def label (i : A) := if h : i.val<4 then f (C.w ⟨i.val,h⟩).val else C.s.z ⟨i.val-4,by have := i.isLt; omega⟩
theorem lu (i : Fin 4) : label C (own i)=f (C.w i).val := by fin_cases i <;> rfl
theorem lz (i : Fin 2) : label C (aux i)=C.s.z i := by fin_cases i <;> rfl
def eligible (i : A) := i.val<4 ∨ label C i ∈ secondary K f c C.fr.j
noncomputable def used (i : A) : Finset V := by classical exact if eligible C i then vertices K.A K.B (label C i) else ∅
noncomputable def omitted (i : A) : Finset V :=
  if label C i∈secondary K f c C.fr.j then omissions K (!c) (label C i) else ∅
theorem usedHit {i p} (h : p∈used C i) : p∈vertices K.A K.B (label C i) := by
  unfold used at h; split at h
  · exact h
  · simp at h
theorem useOf {i p} (en : eligible C i) (h : p∈vertices K.A K.B (label C i)) : p∈used C i := by
  classical
  simpa only [used,if_pos en] using h
theorem linj (ho : ∀v,Owns K.A K.B v (f v)) : Function.Injective (label C) := by
  intro i j eq
  dsimp only [label] at eq
  split at eq <;> split at eq
  · have pc (s) := (coreMem.mp (Finset.mem_sdiff.mp (C.subset (C.w s).property)).1).1
    have e := sameOwnerInjective ho ((pc _).trans (pc _).symm) eq
    exact Fin.ext (congrArg (fun x : Fin 4 => x.val) (C.w.injective (Subtype.ext e)))
  · exact (memUnused.mp (C.s.unused _) _ eq).elim
  · exact (memUnused.mp (C.s.unused _) _ eq.symm).elim
  · have e := congrArg Fin.val (C.s.injZ eq)
    exact Fin.ext (by simp only at e; omega)
end Cached8101.FullSix
