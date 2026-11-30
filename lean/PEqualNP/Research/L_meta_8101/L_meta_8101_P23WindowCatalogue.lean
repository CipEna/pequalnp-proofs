import PEqualNP.Research.L_meta_8101.L_meta_8101_P23AtomCatalogue
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Raise
namespace Cached8101.Cross.BlockBudget.Front21.Catalogue23
def admits (D:Caps) (a:Atom):Bool:=decide (
  en a.n a.h≤D.z ∧ a.n*a.v≤D.x ∧
  if a.extra then a.mt≤D.y ∧ a.mf≤D.w else
    a.h≤a.g+D.y ∧ a.v≤a.b+D.w ∧ ce a.t a.g≤D.z ∧ a.t*a.b≤D.x)
theorem actualAdmits {m a} (old:Local m a):admits m.D a=true:=by
  obtain ⟨_,_,_,_,pr,_,_,_,back,_,_,_,_,_,om⟩:=old
  unfold admits;apply decide_eq_true;refine ⟨pr.2.1,pr.2.2,?_⟩
  by_cases ex:a.extra=true
  · have eq:a.role=1:=beq_iff_eq.mp ex
    have notPure:a.pure=false:=by simp [Atom.pure,eq]
    simp only [ex,notPure,ite_true,ite_false,Bool.false_eq_true] at om ⊢
    exact om.2
  · simp only [ex,ite_false] at back ⊢
    exact ⟨back.1,back.2.1,back.2.2.1,back.2.2.2.1⟩
def covers (m:Params) (codes:List Nat):Prop:=∀a,Local m a → 0<m.num a.role → a∈codes.map decode
theorem exactCovers {m cs} (h:exactList m cs):covers m cs:=by
  intro a l p
  have ok:cs.all (fun n=>decide (decode n∈cs.map decode))=true:=by
    apply List.all_eq_true.mpr;intro n mem;exact decide_eq_true (List.mem_map.mpr ⟨n,mem,rfl⟩)
  exact of_decide_eq_true (sound h (p:=fun a=>decide (a∈cs.map decode)) ok a l p)
def select (D:Caps) (cs:List Nat):List Nat:=cs.filter (fun n=>admits D (decode n))
theorem subCover {m D cs sub} (h:exactList {m with D:=D} cs) (up:Raised m.D D)
    (cut:select m.D cs=sub):covers m sub:=by
  intro a loc pos
  obtain ⟨n,nm,eq⟩:=List.mem_map.mp (exactCovers h a (relaxLocal up loc) pos)
  apply List.mem_map.mpr;refine ⟨n,?_,eq⟩
  rw [←cut];exact List.mem_filter.mpr ⟨nm,eq ▸ actualAdmits loc⟩
theorem coveredSound {m cs} (h:covers m cs) {p:Atom→Bool} (ok:cs.all (fun n=>p (decode n))=true):
    ∀a,Local m a → 0<m.num a.role → p a=true:=by
  intro a loc pos;obtain ⟨n,nm,rfl⟩:=List.mem_map.mp (h a loc pos)
  exact List.all_eq_true.mp ok _ nm
end Cached8101.Cross.BlockBudget.Front21.Catalogue23
#print axioms Cached8101.Cross.BlockBudget.Front21.Catalogue23.subCover
