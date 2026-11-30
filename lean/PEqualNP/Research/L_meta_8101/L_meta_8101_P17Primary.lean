import PEqualNP.Research.L_meta_8101.L_meta_8101_P17PrimaryData
namespace Cached8101.Cross.BlockBudget.Cert17
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
theorem primaryCertificate:purePool.all primaryLane=true:=by decide +kernel
theorem primaryShapes {r s l:Item} (rr:Three.Valid 8 1 D r) (ss:Three.Valid 8 1 D s) (ll:Three.Valid 8 0 D l)
    (fits:Fits ThreeBank.bound 9 8 3 1 D r s l):(project r,project s,project l)∈shapes:=by
  obtain ⟨_,ns,hh,vv,_,_,enb,x,_,_,d⟩:=fits
  have eq:=payEq ⟨8-(r.n+s.n+l.n),by omega⟩ ⟨10-(en r.n r.h+en s.n s.h+en l.n l.h),by omega⟩
  have enuf:enough (project r) (project s) (project l):=by
    change 65≤11+r.h*(9-r.h-r.v)+s.h*(9-s.h-s.v)+l.h*min 1 (9-l.h)+ThreeBank.bound 3 _ _ 4 at d
    rw [←eq] at d
    exact ⟨ns,hh,vv,enb,x,d⟩
  have top:=(List.all_eq_true.mp primaryCertificate) _ (primaryPure rr)
  have left:=(List.all_eq_true.mp top) _ (primaryPure ss)
  exact of_decide_eq_true ((List.all_eq_true.mp left) _ (primaryMixed ll)) enuf
end Cached8101.Cross.BlockBudget.Cert17
