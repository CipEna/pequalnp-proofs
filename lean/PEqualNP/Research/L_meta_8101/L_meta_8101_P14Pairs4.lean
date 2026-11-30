import PEqualNP.Research.L_meta_8101.L_meta_8101_P14PairNumeric
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Guard4L
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Guard4R
namespace Cached8101.Cross.Hall
set_option maxHeartbeats 120000000
set_option maxRecDepth 100000
def Pair4 (i j:Fin 120):Prop:=checkPair (oriented 4 false) (tab4L j) (tab4R i) (m3 i) (m3 j)
instance (i j):Decidable (Pair4 i j):=by unfold Pair4;infer_instance
theorem pair4v0:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨0+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v5:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨5+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v10:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨10+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v15:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨15+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v20:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨20+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v25:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨25+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v30:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨30+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v35:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨35+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v40:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨40+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v45:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨45+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v50:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨50+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v55:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨55+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v60:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨60+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v65:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨65+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v70:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨70+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v75:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨75+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v80:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨80+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v85:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨85+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v90:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨90+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v95:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨95+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v100:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨100+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v105:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨105+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v110:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨110+i.val,by omega⟩ j:=by decide +kernel
theorem pair4v115:∀i:Fin 5,∀j:Fin 120,Pair4 ⟨115+i.val,by omega⟩ j:=by decide +kernel
theorem pairs4 (i j:Fin 120):Pair4 i j:=by
  have use {a b:Fin 120} (p:Pair4 a j) (eq:a.val=b.val):Pair4 b j:=Fin.ext eq ▸ p
  by_cases h0:i.val<5
  · exact use (pair4v0 ⟨i.val-0,by omega⟩ j) (by change 0+(i.val-0)=i.val;omega)
  by_cases h5:i.val<10
  · exact use (pair4v5 ⟨i.val-5,by omega⟩ j) (by change 5+(i.val-5)=i.val;omega)
  by_cases h10:i.val<15
  · exact use (pair4v10 ⟨i.val-10,by omega⟩ j) (by change 10+(i.val-10)=i.val;omega)
  by_cases h15:i.val<20
  · exact use (pair4v15 ⟨i.val-15,by omega⟩ j) (by change 15+(i.val-15)=i.val;omega)
  by_cases h20:i.val<25
  · exact use (pair4v20 ⟨i.val-20,by omega⟩ j) (by change 20+(i.val-20)=i.val;omega)
  by_cases h25:i.val<30
  · exact use (pair4v25 ⟨i.val-25,by omega⟩ j) (by change 25+(i.val-25)=i.val;omega)
  by_cases h30:i.val<35
  · exact use (pair4v30 ⟨i.val-30,by omega⟩ j) (by change 30+(i.val-30)=i.val;omega)
  by_cases h35:i.val<40
  · exact use (pair4v35 ⟨i.val-35,by omega⟩ j) (by change 35+(i.val-35)=i.val;omega)
  by_cases h40:i.val<45
  · exact use (pair4v40 ⟨i.val-40,by omega⟩ j) (by change 40+(i.val-40)=i.val;omega)
  by_cases h45:i.val<50
  · exact use (pair4v45 ⟨i.val-45,by omega⟩ j) (by change 45+(i.val-45)=i.val;omega)
  by_cases h50:i.val<55
  · exact use (pair4v50 ⟨i.val-50,by omega⟩ j) (by change 50+(i.val-50)=i.val;omega)
  by_cases h55:i.val<60
  · exact use (pair4v55 ⟨i.val-55,by omega⟩ j) (by change 55+(i.val-55)=i.val;omega)
  by_cases h60:i.val<65
  · exact use (pair4v60 ⟨i.val-60,by omega⟩ j) (by change 60+(i.val-60)=i.val;omega)
  by_cases h65:i.val<70
  · exact use (pair4v65 ⟨i.val-65,by omega⟩ j) (by change 65+(i.val-65)=i.val;omega)
  by_cases h70:i.val<75
  · exact use (pair4v70 ⟨i.val-70,by omega⟩ j) (by change 70+(i.val-70)=i.val;omega)
  by_cases h75:i.val<80
  · exact use (pair4v75 ⟨i.val-75,by omega⟩ j) (by change 75+(i.val-75)=i.val;omega)
  by_cases h80:i.val<85
  · exact use (pair4v80 ⟨i.val-80,by omega⟩ j) (by change 80+(i.val-80)=i.val;omega)
  by_cases h85:i.val<90
  · exact use (pair4v85 ⟨i.val-85,by omega⟩ j) (by change 85+(i.val-85)=i.val;omega)
  by_cases h90:i.val<95
  · exact use (pair4v90 ⟨i.val-90,by omega⟩ j) (by change 90+(i.val-90)=i.val;omega)
  by_cases h95:i.val<100
  · exact use (pair4v95 ⟨i.val-95,by omega⟩ j) (by change 95+(i.val-95)=i.val;omega)
  by_cases h100:i.val<105
  · exact use (pair4v100 ⟨i.val-100,by omega⟩ j) (by change 100+(i.val-100)=i.val;omega)
  by_cases h105:i.val<110
  · exact use (pair4v105 ⟨i.val-105,by omega⟩ j) (by change 105+(i.val-105)=i.val;omega)
  by_cases h110:i.val<115
  · exact use (pair4v110 ⟨i.val-110,by omega⟩ j) (by change 110+(i.val-110)=i.val;omega)
  exact use (pair4v115 ⟨i.val-115,by omega⟩ j) (by change 115+(i.val-115)=i.val;omega)
end Cached8101.Cross.Hall
