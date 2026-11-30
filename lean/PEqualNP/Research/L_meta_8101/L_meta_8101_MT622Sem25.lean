import PEqualNP.Research.L_meta_8101.L_meta_8101_MT622Value
namespace Cached8101.MT622Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
theorem rules75 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,2,2⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input75 (value J) := by
  classical
  exact {
    c10174 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 2 6 (by decide) (by decide) h0 h1).symm)
    c10175 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 2 7 (by decide) (by decide) h0 h1).symm)
    c10176 := cutNP (fun h0 h1 => h1 h0.1)
    c10186 := cutNP (fun h0 h1 => h1 h0.1)
    c10187 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10196 := cutNP (fun h0 h1 => h1 h0.1)
    c10197 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10198 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c10199 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10200 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10201 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c10202 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c10203 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10204 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10205 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10206 := cutNP (fun h0 h1 => h1 h0.1)
    c10207 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10208 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c10209 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10210 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10211 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c10212 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c10213 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10214 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10215 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10216 := cutNP (fun h0 h1 => h1 h0.1)
    c10217 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10224 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10226 := cutNP (fun h0 h1 => h1 h0.1)
    c10227 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10235 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10236 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 7 2 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 7 2 r) ex h1 h2 h3 h4 h5 h6))
    c10238 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 3 1 (by decide) (by decide) h0 h1).symm)
    c10239 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 3 2 (by decide) (by decide) h0 h1).symm)
    c10240 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 3 3 (by decide) (by decide) h0 h1).symm)
    c10241 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 3 4 (by decide) (by decide) h0 h1).symm)
    c10242 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 3 5 (by decide) (by decide) h0 h1).symm)
    c10243 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 3 6 (by decide) (by decide) h0 h1).symm)
    c10244 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 3 7 (by decide) (by decide) h0 h1).symm)
    c10245 := cutNP (fun h0 h1 => h1 h0.1)
    c10255 := cutNP (fun h0 h1 => h1 h0.1)
    c10256 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10265 := cutNP (fun h0 h1 => h1 h0.1)
    c10266 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10267 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c10268 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10269 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10270 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c10271 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c10272 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10273 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10274 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10275 := cutNP (fun h0 h1 => h1 h0.1)
    c10276 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10277 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c10278 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10279 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10280 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c10281 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c10282 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10283 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10284 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10285 := cutNP (fun h0 h1 => h1 h0.1)
    c10286 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10293 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10295 := cutNP (fun h0 h1 => h1 h0.1)
    c10296 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10304 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10305 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 7 3 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 7 3 r) ex h1 h2 h3 h4 h5 h6))
    c10306 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 4 0 (by decide) (by decide) h0 h1).symm)
    c10307 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 4 1 (by decide) (by decide) h0 h1).symm)
    c10308 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 4 2 (by decide) (by decide) h0 h1).symm)
    c10310 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 4 4 (by decide) (by decide) h0 h1).symm)
    c10311 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 4 5 (by decide) (by decide) h0 h1).symm)
    c10312 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 4 6 (by decide) (by decide) h0 h1).symm)
    c10313 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 4 7 (by decide) (by decide) h0 h1).symm)
    c10314 := cutNP (fun h0 h1 => h1 h0.1)
    c10324 := cutNP (fun h0 h1 => h1 h0.1)
    c10325 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10334 := cutNP (fun h0 h1 => h1 h0.1)
  }
theorem rules76 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,2,2⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input76 (value J) := by
  classical
  exact {
    c10335 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10336 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c10337 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10338 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10339 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c10340 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c10341 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10342 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10343 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10344 := cutNP (fun h0 h1 => h1 h0.1)
    c10345 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10346 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c10347 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10348 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10349 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c10350 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c10351 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10352 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10353 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10354 := cutNP (fun h0 h1 => h1 h0.1)
    c10355 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10362 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10364 := cutNP (fun h0 h1 => h1 h0.1)
    c10365 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10373 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10374 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 7 4 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 7 4 r) ex h1 h2 h3 h4 h5 h6))
    c10377 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 5 2 (by decide) (by decide) h0 h1).symm)
    c10378 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 5 3 (by decide) (by decide) h0 h1).symm)
    c10380 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 5 5 (by decide) (by decide) h0 h1).symm)
    c10381 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 5 6 (by decide) (by decide) h0 h1).symm)
    c10383 := cutNP (fun h0 h1 => h1 h0.1)
    c10393 := cutNP (fun h0 h1 => h1 h0.1)
    c10394 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10403 := cutNP (fun h0 h1 => h1 h0.1)
    c10404 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10405 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c10406 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10407 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10408 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c10410 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10411 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10412 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10413 := cutNP (fun h0 h1 => h1 h0.1)
    c10414 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10415 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c10416 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10417 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10418 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c10420 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10421 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10422 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10423 := cutNP (fun h0 h1 => h1 h0.1)
    c10424 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10431 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10433 := cutNP (fun h0 h1 => h1 h0.1)
    c10434 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10442 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10443 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 7 5 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 7 5 r) ex h1 h2 h3 h4 h5 h6))
    c10446 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 6 2 (by decide) (by decide) h0 h1).symm)
    c10447 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 6 3 (by decide) (by decide) h0 h1).symm)
    c10448 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 6 4 (by decide) (by decide) h0 h1).symm)
    c10449 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 6 5 (by decide) (by decide) h0 h1).symm)
    c10450 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 6 6 (by decide) (by decide) h0 h1).symm)
    c10451 := cutNNP (fun h0 h1 h2 => h2 (extraOwn J.toIndex true 1 6 7 (by decide) (by decide) h0 h1).symm)
    c10452 := cutNP (fun h0 h1 => h1 h0.1)
    c10462 := cutNP (fun h0 h1 => h1 h0.1)
    c10463 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10472 := cutNP (fun h0 h1 => h1 h0.1)
    c10473 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10474 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
    c10475 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10476 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10477 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 3 (by decide) h1).symm)
    c10478 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c10479 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10480 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10481 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10482 := cutNP (fun h0 h1 => h1 h0.1)
    c10483 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10484 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 0 (by decide) h1).symm)
  }
theorem rules77 {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,2,2⟩ : Shape)) (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : Input77 (value J) := by
  classical
  exact {
    c10485 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 1 (by decide) h1).symm)
    c10486 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 2 (by decide) h1).symm)
    c10488 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 4 (by decide) h1).symm)
    c10489 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 5 (by decide) h1).symm)
    c10490 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10491 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10492 := cutNP (fun h0 h1 => h1 h0.1)
    c10493 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10500 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 6 (by decide) h1).symm)
    c10502 := cutNP (fun h0 h1 => h1 h0.1)
    c10503 := cutNN (fun h0 h1 => h0.2.1 h1)
    c10511 := cutNNP (fun h0 h1 h2 => h2 (h0.2.2 7 (by decide) h1).symm)
    c10512 := cutPPPPPPP (fun h0 h1 h2 h3 h4 h5 h6 => (row J.toIndex ho pref true 7 6 (by decide) (by decide) (by decide)).elim (fun h => h0 h) (fun ex => none1 (P := fun r => omitAt J.toIndex true 7 6 r) ex h1 h2 h3 h4 h5 h6))
    c10529 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 0 (by decide) h0 h1)
    c10530 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 1 (by decide) h0 h1)
    c10531 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 2 (by decide) h0 h1)
    c10532 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 3 (by decide) h0 h1)
    c10533 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 4 (by decide) h0 h1)
    c10534 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 5 (by decide) h0 h1)
    c10535 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 6 (by decide) h0 h1)
    c10536 := cutNN (fun h0 h1 => pureAbs J.toIndex true 2 7 (by decide) h0 h1)
    c10537 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 0 (by decide) h0 h1)
    c10538 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 1 (by decide) h0 h1)
    c10539 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 2 (by decide) h0 h1)
    c10540 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 3 (by decide) h0 h1)
    c10541 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 4 (by decide) h0 h1)
    c10542 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 5 (by decide) h0 h1)
    c10543 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 6 (by decide) h0 h1)
    c10544 := cutNN (fun h0 h1 => pureAbs J.toIndex true 3 7 (by decide) h0 h1)
    c10547 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10549 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10550 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10552 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10553 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10554 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10556 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10557 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10558 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10559 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10576 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 2 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 2 ≤ 0) l))
    c10580 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10582 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10583 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10585 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10586 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10587 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10589 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10590 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10591 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10592 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10593 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 3 ≤ 0) l))
    c10595 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 3 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10598 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10600 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10601 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10603 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10604 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10605 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10607 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10608 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10609 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10610 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10611 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 6 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 6 ≤ 0) l))
    c10613 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 6 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 6 ≤ 2) l))
    c10614 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 6 from h0,show J.r false 1 = 3 from h1] at l
        exact (by decide : ¬ 6 ≤ 3) l))
    c10617 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 2 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
    c10619 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 3 ≤ 1) l))
    c10620 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 3 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 3 ≤ 2) l))
    c10622 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 4 ≤ 1) l))
    c10623 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 4 ≤ 2) l))
    c10624 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 4 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 4 ≤ 3) l))
    c10626 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 1 from h3] at l
        exact (by decide : ¬ 5 ≤ 1) l))
    c10627 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 2 from h3] at l
        exact (by decide : ¬ 5 ≤ 2) l))
    c10628 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 3 from h3] at l
        exact (by decide : ¬ 5 ≤ 3) l))
    c10629 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 0 = 5 from h2, show J.r true 1 = 4 from h3] at l
        exact (by decide : ¬ 5 ≤ 4) l))
    c10630 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 7 from h0,show J.r false 1 = 0 from h1] at l
        exact (by decide : ¬ 7 ≤ 0) l))
    c10632 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 7 from h0,show J.r false 1 = 2 from h1] at l
        exact (by decide : ¬ 7 ≤ 2) l))
    c10633 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 7 from h0,show J.r false 1 = 3 from h1] at l
        exact (by decide : ¬ 7 ≤ 3) l))
    c10634 := cutNN (fun h0 h1 => (by
        have l := (J.sorted 0 1 (by decide) (by decide) (by decide)).1
        rw [show J.r false 0 = 7 from h0,show J.r false 1 = 6 from h1] at l
        exact (by decide : ¬ 7 ≤ 6) l))
    c10652 := cutNNNN (fun h0 h1 h2 h3 => (by
        have l := (J.sorted 1 2 (by decide) (by decide) (by decide)).2 (h0.trans h1.symm)
        rw [show J.r true 1 = 2 from h2, show J.r true 2 = 1 from h3] at l
        exact (by decide : ¬ 2 ≤ 1) l))
  }

end Cached8101.MT622Trace
