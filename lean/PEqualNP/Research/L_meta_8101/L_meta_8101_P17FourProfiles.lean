import PEqualNP.Research.L_meta_8101.L_meta_8101_P17Primary
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17BackupData
namespace Cached8101.Cross.BlockBudget.Cert17
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
theorem backupCertificate:shapes.all lane=true:=by decide +kernel
theorem fourProfiles {r s l:Item} (rr:Three.Valid 8 1 D r) (ss:Three.Valid 8 1 D s) (ll:Three.Valid 8 0 D l)
    (fits:Fits ThreeBank.bound 9 8 3 1 D r s l):(r,s,l)∈profiles:=by
  let q:Prim×Prim×Prim:=(project r,project s,project l)
  have qmem:q∈shapes:=primaryShapes rr ss ll fits
  obtain ⟨a,b,c⟩:=of_decide_eq_true ((List.all_eq_true.mp covered) _ qmem)
  have h:=(List.all_eq_true.mp backupCertificate) q qmem
  have hr:=(List.all_eq_true.mp h) r (backMem rr a)
  have hs:=(List.all_eq_true.mp hr) s (backMem ss b)
  have hl:=of_decide_eq_true ((List.all_eq_true.mp hs) l (backMem ll c))
  obtain ⟨t,_,_,_,g,_,_,_,z,x,_⟩:=fits
  exact hl ⟨t,g,z,x⟩
theorem consequences {r s l:Item} (h:(r,s,l)∈profiles):r.t=3 ∧ s.t=3 ∧ l.g=0:=by
  have certified:profiles.all (fun q=>decide (q.1.t=3 ∧ q.2.1.t=3 ∧ q.2.2.g=0))=true:=by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp certified) _ h)
end Cached8101.Cross.BlockBudget.Cert17
#print axioms Cached8101.Cross.BlockBudget.Cert17.fourProfiles
