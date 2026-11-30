import PEqualNP.Research.L_meta_8101.L_meta_8101_P14PairNumeric
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Guard1L
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Guard1R
namespace Cached8101.Cross.Hall
set_option maxHeartbeats 120000000
set_option maxRecDepth 100000
def Pair1 (i j:Fin 120):Prop:=checkPair (oriented 1 false) (tab1L j) (tab1R i) (m3 i) (m3 j)
instance (i j):Decidable (Pair1 i j):=by unfold Pair1;infer_instance
theorem pair1v0:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨0+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v5:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨5+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v10:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨10+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v15:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨15+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v20:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨20+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v25:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨25+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v30:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨30+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v35:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨35+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v40:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨40+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v45:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨45+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v50:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨50+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v55:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨55+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v60:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨60+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v65:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨65+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v70:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨70+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v75:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨75+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v80:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨80+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v85:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨85+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v90:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨90+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v95:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨95+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v100:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨100+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v105:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨105+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v110:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨110+i.val,by omega⟩ j:=by decide +kernel
theorem pair1v115:∀i:Fin 5,∀j:Fin 120,Pair1 ⟨115+i.val,by omega⟩ j:=by decide +kernel
theorem pairs1 (i j:Fin 120):Pair1 i j:=by
  have use {a b:Fin 120} (p:Pair1 a j) (eq:a.val=b.val):Pair1 b j:=Fin.ext eq ▸ p
  by_cases h0:i.val<5
  · exact use (pair1v0 ⟨i.val-0,by omega⟩ j) (by change 0+(i.val-0)=i.val;omega)
  by_cases h5:i.val<10
  · exact use (pair1v5 ⟨i.val-5,by omega⟩ j) (by change 5+(i.val-5)=i.val;omega)
  by_cases h10:i.val<15
  · exact use (pair1v10 ⟨i.val-10,by omega⟩ j) (by change 10+(i.val-10)=i.val;omega)
  by_cases h15:i.val<20
  · exact use (pair1v15 ⟨i.val-15,by omega⟩ j) (by change 15+(i.val-15)=i.val;omega)
  by_cases h20:i.val<25
  · exact use (pair1v20 ⟨i.val-20,by omega⟩ j) (by change 20+(i.val-20)=i.val;omega)
  by_cases h25:i.val<30
  · exact use (pair1v25 ⟨i.val-25,by omega⟩ j) (by change 25+(i.val-25)=i.val;omega)
  by_cases h30:i.val<35
  · exact use (pair1v30 ⟨i.val-30,by omega⟩ j) (by change 30+(i.val-30)=i.val;omega)
  by_cases h35:i.val<40
  · exact use (pair1v35 ⟨i.val-35,by omega⟩ j) (by change 35+(i.val-35)=i.val;omega)
  by_cases h40:i.val<45
  · exact use (pair1v40 ⟨i.val-40,by omega⟩ j) (by change 40+(i.val-40)=i.val;omega)
  by_cases h45:i.val<50
  · exact use (pair1v45 ⟨i.val-45,by omega⟩ j) (by change 45+(i.val-45)=i.val;omega)
  by_cases h50:i.val<55
  · exact use (pair1v50 ⟨i.val-50,by omega⟩ j) (by change 50+(i.val-50)=i.val;omega)
  by_cases h55:i.val<60
  · exact use (pair1v55 ⟨i.val-55,by omega⟩ j) (by change 55+(i.val-55)=i.val;omega)
  by_cases h60:i.val<65
  · exact use (pair1v60 ⟨i.val-60,by omega⟩ j) (by change 60+(i.val-60)=i.val;omega)
  by_cases h65:i.val<70
  · exact use (pair1v65 ⟨i.val-65,by omega⟩ j) (by change 65+(i.val-65)=i.val;omega)
  by_cases h70:i.val<75
  · exact use (pair1v70 ⟨i.val-70,by omega⟩ j) (by change 70+(i.val-70)=i.val;omega)
  by_cases h75:i.val<80
  · exact use (pair1v75 ⟨i.val-75,by omega⟩ j) (by change 75+(i.val-75)=i.val;omega)
  by_cases h80:i.val<85
  · exact use (pair1v80 ⟨i.val-80,by omega⟩ j) (by change 80+(i.val-80)=i.val;omega)
  by_cases h85:i.val<90
  · exact use (pair1v85 ⟨i.val-85,by omega⟩ j) (by change 85+(i.val-85)=i.val;omega)
  by_cases h90:i.val<95
  · exact use (pair1v90 ⟨i.val-90,by omega⟩ j) (by change 90+(i.val-90)=i.val;omega)
  by_cases h95:i.val<100
  · exact use (pair1v95 ⟨i.val-95,by omega⟩ j) (by change 95+(i.val-95)=i.val;omega)
  by_cases h100:i.val<105
  · exact use (pair1v100 ⟨i.val-100,by omega⟩ j) (by change 100+(i.val-100)=i.val;omega)
  by_cases h105:i.val<110
  · exact use (pair1v105 ⟨i.val-105,by omega⟩ j) (by change 105+(i.val-105)=i.val;omega)
  by_cases h110:i.val<115
  · exact use (pair1v110 ⟨i.val-110,by omega⟩ j) (by change 110+(i.val-110)=i.val;omega)
  exact use (pair1v115 ⟨i.val-115,by omega⟩ j) (by change 115+(i.val-115)=i.val;omega)
end Cached8101.Cross.Hall
