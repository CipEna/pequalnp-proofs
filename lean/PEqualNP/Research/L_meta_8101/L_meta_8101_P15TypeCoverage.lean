import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MixedType
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1000000

def TypesCover (ls:List Cert) (rest:List (TypeCount×Caps)) (coarse:List Caps) (k a b p q m:Nat):Prop:=
  ∀l:Fin (m+1),∀r:Fin (m-l.val+1),∀D∈coarse,
    let t:TypeCount:=⟨l,r,m-l.val-r.val⟩
    (t,D)∈rest ∨ (ls.any fun C=>decide (TypeCut C t k a b p q D))=true
instance (ls rest coarse k a b p q m):Decidable (TypesCover ls rest coarse k a b p q m):=by unfold TypesCover;infer_instance

def TypesTable (rest:List (TypeCount×Caps)) (coarse:List Caps) (k a b p q m d r:Nat):Prop:=
  ∃ls:List Cert,(∀C∈ls,TypeValid C k a b d r) ∧ TypesCover ls rest coarse k a b p q m
theorem typesApply (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool) {ls base k a b p q m d r}
    (tab:TypesTable ls base k a b p q m d r)
    (hk:(paired f).card=k) (ha:(core K.A K.B c).card=a) (hb:(core K.A K.B (!c)).card=b)
    (hp:(pureSigns K f c).card=p) (hq:(pureSigns K f (!c)).card=q) (hm:(mixed K f c).card=m)
    (cap:∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤d)
    (row:∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤r) (inBase:actual K f c∈base):
    (countTypes K f c,actual K f c)∈ls:=by
  obtain ⟨cs,ok,check⟩:=tab
  let T:=countTypes K f c
  have sum:T.l+T.r+T.b=m:=(typeTotal K f c).trans hm
  have hit:=check ⟨T.l,by omega⟩ ⟨T.r,by change T.r<m-T.l+1;omega⟩ _ inBase
  dsimp only at hit
  rw [show m-T.l-T.r=T.b by omega] at hit
  rcases hit with yes|no
  · exact yes
  obtain ⟨C,cm,cuts⟩:=List.any_eq_true.mp no
  have valid:=ok C cm;rw [←hk,←ha,←hb] at valid
  have bad:=typeSound K ho pref tight c C cap row valid
  rw [hk,ha,hb,hp,hq] at bad
  exact (bad (of_decide_eq_true cuts)).elim
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.typesApply
