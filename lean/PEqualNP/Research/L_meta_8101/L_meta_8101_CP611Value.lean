import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairOrdering
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP611TraceInput
namespace Cached8101.CP611Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
def value {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,1,1⟩ : Shape)) (n : Nat) : Prop := match n with
  | 1 => edge J.toIndex 0 0
  | 2 => edge J.toIndex 0 1
  | 3 => edge J.toIndex 1 0
  | 4 => edge J.toIndex 1 1
  | 5 => edge J.toIndex 0 2
  | 6 => edge J.toIndex 1 2
  | 7 => edge J.toIndex 0 3
  | 8 => edge J.toIndex 1 3
  | 9 => edge J.toIndex 0 4
  | 10 => edge J.toIndex 1 4
  | 11 => edge J.toIndex 0 5
  | 12 => edge J.toIndex 1 5
  | 13 => edge J.toIndex 0 6
  | 14 => edge J.toIndex 1 6
  | 15 => edge J.toIndex 2 0
  | 16 => edge J.toIndex 2 1
  | 17 => edge J.toIndex 2 2
  | 18 => edge J.toIndex 2 3
  | 19 => edge J.toIndex 2 4
  | 20 => edge J.toIndex 2 5
  | 21 => edge J.toIndex 2 6
  | 22 => edge J.toIndex 3 0
  | 23 => edge J.toIndex 3 1
  | 24 => edge J.toIndex 3 2
  | 25 => edge J.toIndex 3 3
  | 26 => edge J.toIndex 3 4
  | 27 => edge J.toIndex 3 5
  | 28 => edge J.toIndex 3 6
  | 29 => edge J.toIndex 4 0
  | 30 => edge J.toIndex 4 1
  | 31 => edge J.toIndex 4 2
  | 32 => edge J.toIndex 4 3
  | 33 => edge J.toIndex 4 4
  | 34 => edge J.toIndex 4 5
  | 35 => edge J.toIndex 4 6
  | 36 => edge J.toIndex 5 0
  | 37 => edge J.toIndex 5 1
  | 38 => edge J.toIndex 5 2
  | 39 => edge J.toIndex 5 3
  | 40 => edge J.toIndex 5 4
  | 41 => edge J.toIndex 5 5
  | 42 => edge J.toIndex 5 6
  | 43 => edge J.toIndex 6 0
  | 44 => edge J.toIndex 6 1
  | 45 => edge J.toIndex 6 2
  | 46 => edge J.toIndex 6 3
  | 47 => edge J.toIndex 6 4
  | 48 => edge J.toIndex 6 5
  | 49 => edge J.toIndex 6 6
  | 50 => g J.toIndex false 0 4
  | 51 => g J.toIndex false 1 4
  | 52 => g J.toIndex false 2 4
  | 53 => g J.toIndex false 3 4
  | 54 => g J.toIndex false 4 4
  | 55 => g J.toIndex false 5 4
  | 56 => g J.toIndex false 6 4
  | 57 => g J.toIndex false 0 1
  | 58 => J.r false 0 = 0
  | 59 => J.r false 0 = 1
  | 60 => J.r false 0 = 2
  | 61 => J.r false 0 = 3
  | 62 => J.r false 0 = 5
  | 63 => g J.toIndex false 0 0
  | 64 => g J.toIndex false 0 2
  | 65 => g J.toIndex false 0 3
  | 66 => g J.toIndex false 0 5
  | 67 => ph J.toIndex false 0 0
  | 68 => ph J.toIndex false 0 1
  | 69 => ph J.toIndex false 0 2
  | 70 => ph J.toIndex false 0 3
  | 71 => pure J.toIndex false 0
  | 72 => pure J.toIndex false 1
  | 73 => pure J.toIndex false 2
  | 74 => pure J.toIndex false 3
  | 75 => g J.toIndex true 0 0
  | 76 => g J.toIndex false 1 0
  | 77 => g J.toIndex false 2 0
  | 78 => g J.toIndex false 3 0
  | 79 => g J.toIndex false 4 0
  | 80 => g J.toIndex false 5 0
  | 81 => g J.toIndex false 6 0
  | 82 => g J.toIndex true 0 1
  | 83 => g J.toIndex false 1 1
  | 84 => g J.toIndex false 2 1
  | 85 => g J.toIndex false 3 1
  | 86 => g J.toIndex false 4 1
  | 87 => g J.toIndex false 5 1
  | 88 => g J.toIndex false 6 1
  | 89 => g J.toIndex true 0 2
  | 90 => g J.toIndex false 1 2
  | 91 => g J.toIndex false 2 2
  | 92 => g J.toIndex false 3 2
  | 93 => g J.toIndex false 4 2
  | 94 => g J.toIndex false 5 2
  | 95 => g J.toIndex false 6 2
  | 96 => g J.toIndex true 0 3
  | 97 => g J.toIndex false 1 3
  | 98 => g J.toIndex false 2 3
  | 99 => g J.toIndex false 3 3
  | 100 => g J.toIndex false 4 3
  | 101 => g J.toIndex false 5 3
  | 102 => g J.toIndex false 6 3
  | 103 => g J.toIndex true 0 5
  | 104 => g J.toIndex false 1 5
  | 105 => g J.toIndex false 2 5
  | 106 => g J.toIndex false 3 5
  | 107 => g J.toIndex false 4 5
  | 108 => g J.toIndex false 5 5
  | 109 => g J.toIndex false 6 5
  | 110 => omitAt J.toIndex false 0 1 0
  | 111 => g J.toIndex true 1 0
  | 112 => g J.toIndex true 2 0
  | 113 => g J.toIndex true 3 0
  | 114 => g J.toIndex true 4 0
  | 115 => g J.toIndex true 5 0
  | 116 => g J.toIndex true 6 0
  | 117 => omitAt J.toIndex false 0 1 1
  | 118 => g J.toIndex true 1 1
  | 119 => g J.toIndex true 2 1
  | 120 => g J.toIndex true 3 1
  | 121 => g J.toIndex true 4 1
  | 122 => g J.toIndex true 5 1
  | 123 => g J.toIndex true 6 1
  | 124 => omitAt J.toIndex false 0 1 2
  | 125 => g J.toIndex true 1 2
  | 126 => g J.toIndex true 2 2
  | 127 => g J.toIndex true 3 2
  | 128 => g J.toIndex true 4 2
  | 129 => g J.toIndex true 5 2
  | 130 => g J.toIndex true 6 2
  | 131 => omitAt J.toIndex false 0 1 3
  | 132 => g J.toIndex true 1 3
  | 133 => g J.toIndex true 2 3
  | 134 => g J.toIndex true 3 3
  | 135 => g J.toIndex true 4 3
  | 136 => g J.toIndex true 5 3
  | 137 => g J.toIndex true 6 3
  | 138 => omitAt J.toIndex false 0 1 5
  | 139 => g J.toIndex true 1 5
  | 140 => g J.toIndex true 2 5
  | 141 => g J.toIndex true 3 5
  | 142 => g J.toIndex true 4 5
  | 143 => g J.toIndex true 5 5
  | 144 => g J.toIndex true 6 5
  | 145 => omitAt J.toIndex false 0 2 0
  | 146 => omitAt J.toIndex false 0 2 1
  | 147 => omitAt J.toIndex false 0 2 2
  | 148 => omitAt J.toIndex false 0 2 3
  | 149 => omitAt J.toIndex false 0 2 5
  | 150 => omitAt J.toIndex false 0 3 0
  | 151 => omitAt J.toIndex false 0 3 1
  | 152 => omitAt J.toIndex false 0 3 2
  | 153 => omitAt J.toIndex false 0 3 3
  | 154 => omitAt J.toIndex false 0 3 5
  | 155 => omitAt J.toIndex false 0 4 0
  | 156 => omitAt J.toIndex false 0 4 1
  | 157 => omitAt J.toIndex false 0 4 2
  | 158 => omitAt J.toIndex false 0 4 3
  | 159 => omitAt J.toIndex false 0 4 5
  | 160 => omitAt J.toIndex false 0 5 0
  | 161 => omitAt J.toIndex false 0 5 1
  | 162 => omitAt J.toIndex false 0 5 2
  | 163 => omitAt J.toIndex false 0 5 3
  | 164 => omitAt J.toIndex false 0 5 5
  | 165 => omitAt J.toIndex false 0 6 0
  | 166 => omitAt J.toIndex false 0 6 1
  | 167 => omitAt J.toIndex false 0 6 2
  | 168 => omitAt J.toIndex false 0 6 3
  | 169 => omitAt J.toIndex false 0 6 5
  | 170 => J.r false 1 = 0
  | 171 => J.r false 1 = 1
  | 172 => J.r false 1 = 2
  | 173 => J.r false 1 = 3
  | 174 => J.r false 1 = 5
  | 175 => ph J.toIndex false 1 0
  | 176 => ph J.toIndex false 1 1
  | 177 => ph J.toIndex false 1 2
  | 178 => ph J.toIndex false 1 3
  | 179 => omitAt J.toIndex false 1 0 0
  | 180 => omitAt J.toIndex false 1 0 1
  | 181 => omitAt J.toIndex false 1 0 2
  | 182 => omitAt J.toIndex false 1 0 3
  | 183 => omitAt J.toIndex false 1 0 5
  | 184 => omitAt J.toIndex false 1 2 0
  | 185 => omitAt J.toIndex false 1 2 1
  | 186 => omitAt J.toIndex false 1 2 2
  | 187 => omitAt J.toIndex false 1 2 3
  | 188 => omitAt J.toIndex false 1 2 5
  | 189 => omitAt J.toIndex false 1 3 0
  | 190 => omitAt J.toIndex false 1 3 1
  | 191 => omitAt J.toIndex false 1 3 2
  | 192 => omitAt J.toIndex false 1 3 3
  | 193 => omitAt J.toIndex false 1 3 5
  | 194 => omitAt J.toIndex false 1 4 0
  | 195 => omitAt J.toIndex false 1 4 1
  | 196 => omitAt J.toIndex false 1 4 2
  | 197 => omitAt J.toIndex false 1 4 3
  | 198 => omitAt J.toIndex false 1 4 5
  | 199 => omitAt J.toIndex false 1 5 0
  | 200 => omitAt J.toIndex false 1 5 1
  | 201 => omitAt J.toIndex false 1 5 2
  | 202 => omitAt J.toIndex false 1 5 3
  | 203 => omitAt J.toIndex false 1 5 5
  | 204 => omitAt J.toIndex false 1 6 0
  | 205 => omitAt J.toIndex false 1 6 1
  | 206 => omitAt J.toIndex false 1 6 2
  | 207 => omitAt J.toIndex false 1 6 3
  | 208 => omitAt J.toIndex false 1 6 5
  | 209 => J.r false 2 = 0
  | 210 => J.r false 2 = 1
  | 211 => J.r false 2 = 2
  | 212 => J.r false 2 = 3
  | 213 => J.r false 2 = 5
  | 214 => ph J.toIndex false 2 0
  | 215 => ph J.toIndex false 2 1
  | 216 => ph J.toIndex false 2 2
  | 217 => ph J.toIndex false 2 3
  | 218 => omitAt J.toIndex false 2 0 0
  | 219 => omitAt J.toIndex false 2 0 1
  | 220 => omitAt J.toIndex false 2 0 2
  | 221 => omitAt J.toIndex false 2 0 3
  | 222 => omitAt J.toIndex false 2 0 5
  | 223 => omitAt J.toIndex false 2 1 0
  | 224 => omitAt J.toIndex false 2 1 1
  | 225 => omitAt J.toIndex false 2 1 2
  | 226 => omitAt J.toIndex false 2 1 3
  | 227 => omitAt J.toIndex false 2 1 5
  | 228 => omitAt J.toIndex false 2 3 0
  | 229 => omitAt J.toIndex false 2 3 1
  | 230 => omitAt J.toIndex false 2 3 2
  | 231 => omitAt J.toIndex false 2 3 3
  | 232 => omitAt J.toIndex false 2 3 5
  | 233 => omitAt J.toIndex false 2 4 0
  | 234 => omitAt J.toIndex false 2 4 1
  | 235 => omitAt J.toIndex false 2 4 2
  | 236 => omitAt J.toIndex false 2 4 3
  | 237 => omitAt J.toIndex false 2 4 5
  | 238 => omitAt J.toIndex false 2 5 0
  | 239 => omitAt J.toIndex false 2 5 1
  | 240 => omitAt J.toIndex false 2 5 2
  | 241 => omitAt J.toIndex false 2 5 3
  | 242 => omitAt J.toIndex false 2 5 5
  | 243 => omitAt J.toIndex false 2 6 0
  | 244 => omitAt J.toIndex false 2 6 1
  | 245 => omitAt J.toIndex false 2 6 2
  | 246 => omitAt J.toIndex false 2 6 3
  | 247 => omitAt J.toIndex false 2 6 5
  | 248 => J.r false 3 = 0
  | 249 => J.r false 3 = 1
  | 250 => J.r false 3 = 2
  | 251 => J.r false 3 = 3
  | 252 => J.r false 3 = 5
  | 253 => ph J.toIndex false 3 0
  | 254 => ph J.toIndex false 3 1
  | 255 => ph J.toIndex false 3 2
  | 256 => ph J.toIndex false 3 3
  | 257 => omitAt J.toIndex false 3 0 0
  | 258 => omitAt J.toIndex false 3 0 1
  | 259 => omitAt J.toIndex false 3 0 2
  | 260 => omitAt J.toIndex false 3 0 3
  | 261 => omitAt J.toIndex false 3 0 5
  | 262 => omitAt J.toIndex false 3 1 0
  | 263 => omitAt J.toIndex false 3 1 1
  | 264 => omitAt J.toIndex false 3 1 2
  | 265 => omitAt J.toIndex false 3 1 3
  | 266 => omitAt J.toIndex false 3 1 5
  | 267 => omitAt J.toIndex false 3 2 0
  | 268 => omitAt J.toIndex false 3 2 1
  | 269 => omitAt J.toIndex false 3 2 2
  | 270 => omitAt J.toIndex false 3 2 3
  | 271 => omitAt J.toIndex false 3 2 5
  | 272 => omitAt J.toIndex false 3 4 0
  | 273 => omitAt J.toIndex false 3 4 1
  | 274 => omitAt J.toIndex false 3 4 2
  | 275 => omitAt J.toIndex false 3 4 3
  | 276 => omitAt J.toIndex false 3 4 5
  | 277 => omitAt J.toIndex false 3 5 0
  | 278 => omitAt J.toIndex false 3 5 1
  | 279 => omitAt J.toIndex false 3 5 2
  | 280 => omitAt J.toIndex false 3 5 3
  | 281 => omitAt J.toIndex false 3 5 5
  | 282 => omitAt J.toIndex false 3 6 0
  | 283 => omitAt J.toIndex false 3 6 1
  | 284 => omitAt J.toIndex false 3 6 2
  | 285 => omitAt J.toIndex false 3 6 3
  | 286 => omitAt J.toIndex false 3 6 5
  | 287 => J.r false 4 = 0
  | 288 => J.r false 4 = 1
  | 289 => J.r false 4 = 2
  | 290 => J.r false 4 = 3
  | 291 => J.r false 4 = 5
  | 292 => ph J.toIndex false 4 0
  | 293 => ph J.toIndex false 4 1
  | 294 => ph J.toIndex false 4 2
  | 295 => ph J.toIndex false 4 3
  | 296 => omitAt J.toIndex false 4 0 0
  | 297 => omitAt J.toIndex false 4 0 1
  | 298 => omitAt J.toIndex false 4 0 2
  | 299 => omitAt J.toIndex false 4 0 3
  | 300 => omitAt J.toIndex false 4 0 5
  | 301 => omitAt J.toIndex false 4 1 0
  | 302 => omitAt J.toIndex false 4 1 1
  | 303 => omitAt J.toIndex false 4 1 2
  | 304 => omitAt J.toIndex false 4 1 3
  | 305 => omitAt J.toIndex false 4 1 5
  | 306 => omitAt J.toIndex false 4 2 0
  | 307 => omitAt J.toIndex false 4 2 1
  | 308 => omitAt J.toIndex false 4 2 2
  | 309 => omitAt J.toIndex false 4 2 3
  | 310 => omitAt J.toIndex false 4 2 5
  | 311 => omitAt J.toIndex false 4 3 0
  | 312 => omitAt J.toIndex false 4 3 1
  | 313 => omitAt J.toIndex false 4 3 2
  | 314 => omitAt J.toIndex false 4 3 3
  | 315 => omitAt J.toIndex false 4 3 5
  | 316 => omitAt J.toIndex false 4 5 0
  | 317 => omitAt J.toIndex false 4 5 1
  | 318 => omitAt J.toIndex false 4 5 2
  | 319 => omitAt J.toIndex false 4 5 3
  | 320 => omitAt J.toIndex false 4 5 5
  | 321 => omitAt J.toIndex false 4 6 0
  | 322 => omitAt J.toIndex false 4 6 1
  | 323 => omitAt J.toIndex false 4 6 2
  | 324 => omitAt J.toIndex false 4 6 3
  | 325 => omitAt J.toIndex false 4 6 5
  | 326 => J.r false 5 = 0
  | 327 => J.r false 5 = 1
  | 328 => J.r false 5 = 2
  | 329 => J.r false 5 = 3
  | 330 => J.r false 5 = 5
  | 331 => ph J.toIndex false 5 0
  | 332 => ph J.toIndex false 5 1
  | 333 => ph J.toIndex false 5 2
  | 334 => ph J.toIndex false 5 3
  | 335 => omitAt J.toIndex false 5 0 0
  | 336 => omitAt J.toIndex false 5 0 1
  | 337 => omitAt J.toIndex false 5 0 2
  | 338 => omitAt J.toIndex false 5 0 3
  | 339 => omitAt J.toIndex false 5 0 5
  | 340 => omitAt J.toIndex false 5 1 0
  | 341 => omitAt J.toIndex false 5 1 1
  | 342 => omitAt J.toIndex false 5 1 2
  | 343 => omitAt J.toIndex false 5 1 3
  | 344 => omitAt J.toIndex false 5 1 5
  | 345 => omitAt J.toIndex false 5 2 0
  | 346 => omitAt J.toIndex false 5 2 1
  | 347 => omitAt J.toIndex false 5 2 2
  | 348 => omitAt J.toIndex false 5 2 3
  | 349 => omitAt J.toIndex false 5 2 5
  | 350 => omitAt J.toIndex false 5 3 0
  | 351 => omitAt J.toIndex false 5 3 1
  | 352 => omitAt J.toIndex false 5 3 2
  | 353 => omitAt J.toIndex false 5 3 3
  | 354 => omitAt J.toIndex false 5 3 5
  | 355 => omitAt J.toIndex false 5 4 0
  | 356 => omitAt J.toIndex false 5 4 1
  | 357 => omitAt J.toIndex false 5 4 2
  | 358 => omitAt J.toIndex false 5 4 3
  | 359 => omitAt J.toIndex false 5 4 5
  | 360 => omitAt J.toIndex false 5 6 0
  | 361 => omitAt J.toIndex false 5 6 1
  | 362 => omitAt J.toIndex false 5 6 2
  | 363 => omitAt J.toIndex false 5 6 3
  | 364 => omitAt J.toIndex false 5 6 5
  | 365 => J.r false 6 = 0
  | 366 => J.r false 6 = 1
  | 367 => J.r false 6 = 2
  | 368 => J.r false 6 = 3
  | 369 => J.r false 6 = 5
  | 370 => ph J.toIndex false 6 0
  | 371 => ph J.toIndex false 6 1
  | 372 => ph J.toIndex false 6 2
  | 373 => ph J.toIndex false 6 3
  | 379 => g J.toIndex true 0 4
  | 385 => g J.toIndex true 1 4
  | 391 => g J.toIndex true 2 4
  | 397 => g J.toIndex true 3 4
  | 403 => g J.toIndex true 4 4
  | 409 => g J.toIndex true 5 4
  | 415 => g J.toIndex true 6 4
  | 416 => own J.toIndex false 6 0
  | 417 => omitAt J.toIndex false 6 0 0
  | 418 => omitAt J.toIndex false 6 0 1
  | 419 => omitAt J.toIndex false 6 0 2
  | 420 => omitAt J.toIndex false 6 0 3
  | 421 => omitAt J.toIndex false 6 0 5
  | 422 => own J.toIndex false 6 1
  | 423 => omitAt J.toIndex false 6 1 0
  | 424 => omitAt J.toIndex false 6 1 1
  | 425 => omitAt J.toIndex false 6 1 2
  | 426 => omitAt J.toIndex false 6 1 3
  | 427 => omitAt J.toIndex false 6 1 5
  | 428 => own J.toIndex false 6 2
  | 429 => omitAt J.toIndex false 6 2 0
  | 430 => omitAt J.toIndex false 6 2 1
  | 431 => omitAt J.toIndex false 6 2 2
  | 432 => omitAt J.toIndex false 6 2 3
  | 433 => omitAt J.toIndex false 6 2 5
  | 434 => own J.toIndex false 6 3
  | 435 => omitAt J.toIndex false 6 3 0
  | 436 => omitAt J.toIndex false 6 3 1
  | 437 => omitAt J.toIndex false 6 3 2
  | 438 => omitAt J.toIndex false 6 3 3
  | 439 => omitAt J.toIndex false 6 3 5
  | 440 => own J.toIndex false 6 4
  | 441 => omitAt J.toIndex false 6 4 0
  | 442 => omitAt J.toIndex false 6 4 1
  | 443 => omitAt J.toIndex false 6 4 2
  | 444 => omitAt J.toIndex false 6 4 3
  | 445 => omitAt J.toIndex false 6 4 5
  | 446 => own J.toIndex false 6 5
  | 447 => omitAt J.toIndex false 6 5 0
  | 448 => omitAt J.toIndex false 6 5 1
  | 449 => omitAt J.toIndex false 6 5 2
  | 450 => omitAt J.toIndex false 6 5 3
  | 451 => omitAt J.toIndex false 6 5 5
  | 452 => J.r true 0 = 0
  | 453 => J.r true 0 = 1
  | 454 => J.r true 0 = 2
  | 455 => J.r true 0 = 3
  | 456 => J.r true 0 = 4
  | 457 => ph J.toIndex true 0 0
  | 458 => ph J.toIndex true 0 1
  | 459 => ph J.toIndex true 0 2
  | 460 => ph J.toIndex true 0 3
  | 461 => pure J.toIndex true 0
  | 462 => pure J.toIndex true 1
  | 463 => pure J.toIndex true 2
  | 464 => pure J.toIndex true 3
  | 465 => omitAt J.toIndex true 0 1 0
  | 466 => omitAt J.toIndex true 0 1 1
  | 467 => omitAt J.toIndex true 0 1 2
  | 468 => omitAt J.toIndex true 0 1 3
  | 469 => omitAt J.toIndex true 0 1 4
  | 470 => omitAt J.toIndex true 0 2 0
  | 471 => omitAt J.toIndex true 0 2 1
  | 472 => omitAt J.toIndex true 0 2 2
  | 473 => omitAt J.toIndex true 0 2 3
  | 474 => omitAt J.toIndex true 0 2 4
  | 475 => omitAt J.toIndex true 0 3 0
  | 476 => omitAt J.toIndex true 0 3 1
  | 477 => omitAt J.toIndex true 0 3 2
  | 478 => omitAt J.toIndex true 0 3 3
  | 479 => omitAt J.toIndex true 0 3 4
  | 480 => omitAt J.toIndex true 0 4 0
  | 481 => omitAt J.toIndex true 0 4 1
  | 482 => omitAt J.toIndex true 0 4 2
  | 483 => omitAt J.toIndex true 0 4 3
  | 484 => omitAt J.toIndex true 0 4 4
  | 485 => omitAt J.toIndex true 0 5 0
  | 486 => omitAt J.toIndex true 0 5 1
  | 487 => omitAt J.toIndex true 0 5 2
  | 488 => omitAt J.toIndex true 0 5 3
  | 489 => omitAt J.toIndex true 0 5 4
  | 490 => omitAt J.toIndex true 0 6 0
  | 491 => omitAt J.toIndex true 0 6 1
  | 492 => omitAt J.toIndex true 0 6 2
  | 493 => omitAt J.toIndex true 0 6 3
  | 494 => omitAt J.toIndex true 0 6 4
  | 495 => J.r true 1 = 0
  | 496 => J.r true 1 = 1
  | 497 => J.r true 1 = 2
  | 498 => J.r true 1 = 3
  | 499 => J.r true 1 = 4
  | 500 => ph J.toIndex true 1 0
  | 501 => ph J.toIndex true 1 1
  | 502 => ph J.toIndex true 1 2
  | 503 => ph J.toIndex true 1 3
  | 504 => omitAt J.toIndex true 1 0 0
  | 505 => omitAt J.toIndex true 1 0 1
  | 506 => omitAt J.toIndex true 1 0 2
  | 507 => omitAt J.toIndex true 1 0 3
  | 508 => omitAt J.toIndex true 1 0 4
  | 509 => omitAt J.toIndex true 1 2 0
  | 510 => omitAt J.toIndex true 1 2 1
  | 511 => omitAt J.toIndex true 1 2 2
  | 512 => omitAt J.toIndex true 1 2 3
  | 513 => omitAt J.toIndex true 1 2 4
  | 514 => omitAt J.toIndex true 1 3 0
  | 515 => omitAt J.toIndex true 1 3 1
  | 516 => omitAt J.toIndex true 1 3 2
  | 517 => omitAt J.toIndex true 1 3 3
  | 518 => omitAt J.toIndex true 1 3 4
  | 519 => omitAt J.toIndex true 1 4 0
  | 520 => omitAt J.toIndex true 1 4 1
  | 521 => omitAt J.toIndex true 1 4 2
  | 522 => omitAt J.toIndex true 1 4 3
  | 523 => omitAt J.toIndex true 1 4 4
  | 524 => omitAt J.toIndex true 1 5 0
  | 525 => omitAt J.toIndex true 1 5 1
  | 526 => omitAt J.toIndex true 1 5 2
  | 527 => omitAt J.toIndex true 1 5 3
  | 528 => omitAt J.toIndex true 1 5 4
  | 529 => omitAt J.toIndex true 1 6 0
  | 530 => omitAt J.toIndex true 1 6 1
  | 531 => omitAt J.toIndex true 1 6 2
  | 532 => omitAt J.toIndex true 1 6 3
  | 533 => omitAt J.toIndex true 1 6 4
  | 534 => J.r true 2 = 0
  | 535 => J.r true 2 = 1
  | 536 => J.r true 2 = 2
  | 537 => J.r true 2 = 3
  | 538 => J.r true 2 = 4
  | 539 => ph J.toIndex true 2 0
  | 540 => ph J.toIndex true 2 1
  | 541 => ph J.toIndex true 2 2
  | 542 => ph J.toIndex true 2 3
  | 543 => omitAt J.toIndex true 2 0 0
  | 544 => omitAt J.toIndex true 2 0 1
  | 545 => omitAt J.toIndex true 2 0 2
  | 546 => omitAt J.toIndex true 2 0 3
  | 547 => omitAt J.toIndex true 2 0 4
  | 548 => omitAt J.toIndex true 2 1 0
  | 549 => omitAt J.toIndex true 2 1 1
  | 550 => omitAt J.toIndex true 2 1 2
  | 551 => omitAt J.toIndex true 2 1 3
  | 552 => omitAt J.toIndex true 2 1 4
  | 553 => omitAt J.toIndex true 2 3 0
  | 554 => omitAt J.toIndex true 2 3 1
  | 555 => omitAt J.toIndex true 2 3 2
  | 556 => omitAt J.toIndex true 2 3 3
  | 557 => omitAt J.toIndex true 2 3 4
  | 558 => omitAt J.toIndex true 2 4 0
  | 559 => omitAt J.toIndex true 2 4 1
  | 560 => omitAt J.toIndex true 2 4 2
  | 561 => omitAt J.toIndex true 2 4 3
  | 562 => omitAt J.toIndex true 2 4 4
  | 563 => omitAt J.toIndex true 2 5 0
  | 564 => omitAt J.toIndex true 2 5 1
  | 565 => omitAt J.toIndex true 2 5 2
  | 566 => omitAt J.toIndex true 2 5 3
  | 567 => omitAt J.toIndex true 2 5 4
  | 568 => omitAt J.toIndex true 2 6 0
  | 569 => omitAt J.toIndex true 2 6 1
  | 570 => omitAt J.toIndex true 2 6 2
  | 571 => omitAt J.toIndex true 2 6 3
  | 572 => omitAt J.toIndex true 2 6 4
  | 573 => J.r true 3 = 0
  | 574 => J.r true 3 = 1
  | 575 => J.r true 3 = 2
  | 576 => J.r true 3 = 3
  | 577 => J.r true 3 = 4
  | 578 => ph J.toIndex true 3 0
  | 579 => ph J.toIndex true 3 1
  | 580 => ph J.toIndex true 3 2
  | 581 => ph J.toIndex true 3 3
  | 582 => omitAt J.toIndex true 3 0 0
  | 583 => omitAt J.toIndex true 3 0 1
  | 584 => omitAt J.toIndex true 3 0 2
  | 585 => omitAt J.toIndex true 3 0 3
  | 586 => omitAt J.toIndex true 3 0 4
  | 587 => omitAt J.toIndex true 3 1 0
  | 588 => omitAt J.toIndex true 3 1 1
  | 589 => omitAt J.toIndex true 3 1 2
  | 590 => omitAt J.toIndex true 3 1 3
  | 591 => omitAt J.toIndex true 3 1 4
  | 592 => omitAt J.toIndex true 3 2 0
  | 593 => omitAt J.toIndex true 3 2 1
  | 594 => omitAt J.toIndex true 3 2 2
  | 595 => omitAt J.toIndex true 3 2 3
  | 596 => omitAt J.toIndex true 3 2 4
  | 597 => omitAt J.toIndex true 3 4 0
  | 598 => omitAt J.toIndex true 3 4 1
  | 599 => omitAt J.toIndex true 3 4 2
  | 600 => omitAt J.toIndex true 3 4 3
  | 601 => omitAt J.toIndex true 3 4 4
  | 602 => omitAt J.toIndex true 3 5 0
  | 603 => omitAt J.toIndex true 3 5 1
  | 604 => omitAt J.toIndex true 3 5 2
  | 605 => omitAt J.toIndex true 3 5 3
  | 606 => omitAt J.toIndex true 3 5 4
  | 607 => omitAt J.toIndex true 3 6 0
  | 608 => omitAt J.toIndex true 3 6 1
  | 609 => omitAt J.toIndex true 3 6 2
  | 610 => omitAt J.toIndex true 3 6 3
  | 611 => omitAt J.toIndex true 3 6 4
  | 612 => J.r true 4 = 0
  | 613 => J.r true 4 = 1
  | 614 => J.r true 4 = 2
  | 615 => J.r true 4 = 3
  | 616 => J.r true 4 = 4
  | 617 => ph J.toIndex true 4 0
  | 618 => ph J.toIndex true 4 1
  | 619 => ph J.toIndex true 4 2
  | 620 => ph J.toIndex true 4 3
  | 621 => omitAt J.toIndex true 4 0 0
  | 622 => omitAt J.toIndex true 4 0 1
  | 623 => omitAt J.toIndex true 4 0 2
  | 624 => omitAt J.toIndex true 4 0 3
  | 625 => omitAt J.toIndex true 4 0 4
  | 626 => omitAt J.toIndex true 4 1 0
  | 627 => omitAt J.toIndex true 4 1 1
  | 628 => omitAt J.toIndex true 4 1 2
  | 629 => omitAt J.toIndex true 4 1 3
  | 630 => omitAt J.toIndex true 4 1 4
  | 631 => omitAt J.toIndex true 4 2 0
  | 632 => omitAt J.toIndex true 4 2 1
  | 633 => omitAt J.toIndex true 4 2 2
  | 634 => omitAt J.toIndex true 4 2 3
  | 635 => omitAt J.toIndex true 4 2 4
  | 636 => omitAt J.toIndex true 4 3 0
  | 637 => omitAt J.toIndex true 4 3 1
  | 638 => omitAt J.toIndex true 4 3 2
  | 639 => omitAt J.toIndex true 4 3 3
  | 640 => omitAt J.toIndex true 4 3 4
  | 641 => omitAt J.toIndex true 4 5 0
  | 642 => omitAt J.toIndex true 4 5 1
  | 643 => omitAt J.toIndex true 4 5 2
  | 644 => omitAt J.toIndex true 4 5 3
  | 645 => omitAt J.toIndex true 4 5 4
  | 646 => omitAt J.toIndex true 4 6 0
  | 647 => omitAt J.toIndex true 4 6 1
  | 648 => omitAt J.toIndex true 4 6 2
  | 649 => omitAt J.toIndex true 4 6 3
  | 650 => omitAt J.toIndex true 4 6 4
  | 651 => J.r true 5 = 0
  | 652 => J.r true 5 = 1
  | 653 => J.r true 5 = 2
  | 654 => J.r true 5 = 3
  | 655 => J.r true 5 = 4
  | 656 => ph J.toIndex true 5 0
  | 657 => ph J.toIndex true 5 1
  | 658 => ph J.toIndex true 5 2
  | 659 => ph J.toIndex true 5 3
  | 660 => omitAt J.toIndex true 5 0 0
  | 661 => omitAt J.toIndex true 5 0 1
  | 662 => omitAt J.toIndex true 5 0 2
  | 663 => omitAt J.toIndex true 5 0 3
  | 664 => omitAt J.toIndex true 5 0 4
  | 665 => omitAt J.toIndex true 5 1 0
  | 666 => omitAt J.toIndex true 5 1 1
  | 667 => omitAt J.toIndex true 5 1 2
  | 668 => omitAt J.toIndex true 5 1 3
  | 669 => omitAt J.toIndex true 5 1 4
  | 670 => omitAt J.toIndex true 5 2 0
  | 671 => omitAt J.toIndex true 5 2 1
  | 672 => omitAt J.toIndex true 5 2 2
  | 673 => omitAt J.toIndex true 5 2 3
  | 674 => omitAt J.toIndex true 5 2 4
  | 675 => omitAt J.toIndex true 5 3 0
  | 676 => omitAt J.toIndex true 5 3 1
  | 677 => omitAt J.toIndex true 5 3 2
  | 678 => omitAt J.toIndex true 5 3 3
  | 679 => omitAt J.toIndex true 5 3 4
  | 680 => omitAt J.toIndex true 5 4 0
  | 681 => omitAt J.toIndex true 5 4 1
  | 682 => omitAt J.toIndex true 5 4 2
  | 683 => omitAt J.toIndex true 5 4 3
  | 684 => omitAt J.toIndex true 5 4 4
  | 685 => omitAt J.toIndex true 5 6 0
  | 686 => omitAt J.toIndex true 5 6 1
  | 687 => omitAt J.toIndex true 5 6 2
  | 688 => omitAt J.toIndex true 5 6 3
  | 689 => omitAt J.toIndex true 5 6 4
  | 690 => J.r true 6 = 0
  | 691 => J.r true 6 = 1
  | 692 => J.r true 6 = 2
  | 693 => J.r true 6 = 3
  | 694 => J.r true 6 = 4
  | 695 => ph J.toIndex true 6 0
  | 696 => ph J.toIndex true 6 1
  | 697 => ph J.toIndex true 6 2
  | 698 => ph J.toIndex true 6 3
  | 734 => own J.toIndex true 6 0
  | 735 => omitAt J.toIndex true 6 0 0
  | 736 => omitAt J.toIndex true 6 0 1
  | 737 => omitAt J.toIndex true 6 0 2
  | 738 => omitAt J.toIndex true 6 0 3
  | 739 => omitAt J.toIndex true 6 0 4
  | 740 => own J.toIndex true 6 1
  | 741 => omitAt J.toIndex true 6 1 0
  | 742 => omitAt J.toIndex true 6 1 1
  | 743 => omitAt J.toIndex true 6 1 2
  | 744 => omitAt J.toIndex true 6 1 3
  | 745 => omitAt J.toIndex true 6 1 4
  | 746 => own J.toIndex true 6 2
  | 747 => omitAt J.toIndex true 6 2 0
  | 748 => omitAt J.toIndex true 6 2 1
  | 749 => omitAt J.toIndex true 6 2 2
  | 750 => omitAt J.toIndex true 6 2 3
  | 751 => omitAt J.toIndex true 6 2 4
  | 752 => own J.toIndex true 6 3
  | 753 => omitAt J.toIndex true 6 3 0
  | 754 => omitAt J.toIndex true 6 3 1
  | 755 => omitAt J.toIndex true 6 3 2
  | 756 => omitAt J.toIndex true 6 3 3
  | 757 => omitAt J.toIndex true 6 3 4
  | 758 => own J.toIndex true 6 4
  | 759 => omitAt J.toIndex true 6 4 0
  | 760 => omitAt J.toIndex true 6 4 1
  | 761 => omitAt J.toIndex true 6 4 2
  | 762 => omitAt J.toIndex true 6 4 3
  | 763 => omitAt J.toIndex true 6 4 4
  | 764 => own J.toIndex true 6 5
  | 765 => omitAt J.toIndex true 6 5 0
  | 766 => omitAt J.toIndex true 6 5 1
  | 767 => omitAt J.toIndex true 6 5 2
  | 768 => omitAt J.toIndex true 6 5 3
  | 769 => omitAt J.toIndex true 6 5 4
  | _ => False
theorem cutP {P0 : Prop} (bad : ¬ P0 → False) : P0 := by
  classical
  exact if a0 : ¬ P0 then (False.elim (bad a0)) else (let z := a0; (Classical.byContradiction (fun n => z n)))

theorem cutPPPP {P0 P1 P2 P3 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → False) : P0 ∨ P1 ∨ P2 ∨ P3 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPP {P0 P1 P2 P3 P4 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutN {P0 : Prop} (bad : P0 → False) : ¬ P0 := by
  classical
  exact if a0 : P0 then (False.elim (bad a0)) else (let z := a0; z)

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNP {P0 P1 P2 : Prop} (bad : P0 → P1 → ¬ P2 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))
theorem selected {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,1,1⟩ : Shape)) (d p r) (hp : p < (⟨6,1,1⟩ : Shape).n d) (h : J.r d p = r) : loc J.toIndex d p r := h ▸ J.localizes d p hp
theorem none0 {P : Nat → Prop} (some : ∃ r, (⟨6,1,1⟩ : Shape).allowed false r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 5) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 4 ∨ (5 ≤ r ∧ r < 6) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none1 {P : Nat → Prop} (some : ∃ r, (⟨6,1,1⟩ : Shape).allowed true r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 4 ∨ (4 ≤ r ∧ r < 5) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none2 {P : Nat → Prop} (some : ∃ r < 4, P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) : False := by
  obtain ⟨r,ok,yes⟩ := some
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> contradiction

end Cached8101.CP611Trace
