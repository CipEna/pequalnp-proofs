import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairTarget
import PEqualNP.Research.L_meta_8101.L_meta_8101_MT631TraceInput
namespace Cached8101.MT631Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
def value {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,3,1⟩ : Shape)) (n : Nat) : Prop := match n with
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
  | 50 => edge J.toIndex 7 0
  | 51 => edge J.toIndex 7 1
  | 52 => edge J.toIndex 7 2
  | 53 => edge J.toIndex 7 3
  | 54 => edge J.toIndex 7 4
  | 55 => edge J.toIndex 7 5
  | 56 => edge J.toIndex 7 6
  | 57 => edge J.toIndex 8 0
  | 58 => edge J.toIndex 8 1
  | 59 => edge J.toIndex 8 2
  | 60 => edge J.toIndex 8 3
  | 61 => edge J.toIndex 8 4
  | 62 => edge J.toIndex 8 5
  | 63 => edge J.toIndex 8 6
  | 64 => g J.toIndex false 0 4
  | 65 => g J.toIndex false 1 4
  | 66 => g J.toIndex false 2 4
  | 67 => g J.toIndex false 3 4
  | 68 => g J.toIndex false 4 4
  | 69 => g J.toIndex false 5 4
  | 70 => g J.toIndex false 6 4
  | 71 => g J.toIndex false 7 4
  | 72 => g J.toIndex false 8 4
  | 73 => g J.toIndex false 0 5
  | 74 => g J.toIndex false 1 5
  | 75 => g J.toIndex false 2 5
  | 76 => g J.toIndex false 3 5
  | 77 => g J.toIndex false 4 5
  | 78 => g J.toIndex false 5 5
  | 79 => g J.toIndex false 6 5
  | 80 => g J.toIndex false 7 5
  | 81 => g J.toIndex false 8 5
  | 82 => g J.toIndex false 0 6
  | 83 => g J.toIndex false 1 6
  | 84 => g J.toIndex false 2 6
  | 85 => g J.toIndex false 3 6
  | 86 => g J.toIndex false 4 6
  | 87 => g J.toIndex false 5 6
  | 88 => g J.toIndex false 6 6
  | 89 => g J.toIndex false 7 6
  | 90 => g J.toIndex false 8 6
  | 91 => g J.toIndex false 0 1
  | 92 => J.r false 0 = 0
  | 93 => J.r false 0 = 1
  | 94 => J.r false 0 = 2
  | 95 => J.r false 0 = 3
  | 96 => J.r false 0 = 7
  | 97 => g J.toIndex false 0 0
  | 98 => g J.toIndex false 0 2
  | 99 => g J.toIndex false 0 3
  | 100 => g J.toIndex false 0 7
  | 101 => ph J.toIndex false 0 0
  | 102 => ph J.toIndex false 0 1
  | 103 => ph J.toIndex false 0 2
  | 104 => ph J.toIndex false 0 3
  | 105 => pure J.toIndex false 0
  | 106 => pure J.toIndex false 1
  | 107 => pure J.toIndex false 2
  | 108 => pure J.toIndex false 3
  | 109 => g J.toIndex true 0 0
  | 110 => g J.toIndex false 1 0
  | 111 => g J.toIndex false 2 0
  | 112 => g J.toIndex false 3 0
  | 113 => g J.toIndex false 4 0
  | 114 => g J.toIndex false 5 0
  | 115 => g J.toIndex false 6 0
  | 116 => g J.toIndex false 7 0
  | 117 => g J.toIndex false 8 0
  | 118 => g J.toIndex true 0 1
  | 119 => g J.toIndex false 1 1
  | 120 => g J.toIndex false 2 1
  | 121 => g J.toIndex false 3 1
  | 122 => g J.toIndex false 4 1
  | 123 => g J.toIndex false 5 1
  | 124 => g J.toIndex false 6 1
  | 125 => g J.toIndex false 7 1
  | 126 => g J.toIndex false 8 1
  | 127 => g J.toIndex true 0 2
  | 128 => g J.toIndex false 1 2
  | 129 => g J.toIndex false 2 2
  | 130 => g J.toIndex false 3 2
  | 131 => g J.toIndex false 4 2
  | 132 => g J.toIndex false 5 2
  | 133 => g J.toIndex false 6 2
  | 134 => g J.toIndex false 7 2
  | 135 => g J.toIndex false 8 2
  | 136 => g J.toIndex true 0 3
  | 137 => g J.toIndex false 1 3
  | 138 => g J.toIndex false 2 3
  | 139 => g J.toIndex false 3 3
  | 140 => g J.toIndex false 4 3
  | 141 => g J.toIndex false 5 3
  | 142 => g J.toIndex false 6 3
  | 143 => g J.toIndex false 7 3
  | 144 => g J.toIndex false 8 3
  | 145 => g J.toIndex true 0 7
  | 146 => g J.toIndex false 1 7
  | 147 => g J.toIndex false 2 7
  | 148 => g J.toIndex false 3 7
  | 149 => g J.toIndex false 4 7
  | 150 => g J.toIndex false 5 7
  | 151 => g J.toIndex false 6 7
  | 152 => g J.toIndex false 7 7
  | 153 => g J.toIndex false 8 7
  | 154 => omitAt J.toIndex false 0 1 0
  | 155 => g J.toIndex true 1 0
  | 156 => g J.toIndex true 2 0
  | 157 => g J.toIndex true 3 0
  | 158 => g J.toIndex true 4 0
  | 159 => g J.toIndex true 5 0
  | 160 => g J.toIndex true 6 0
  | 161 => omitAt J.toIndex false 0 1 1
  | 162 => g J.toIndex true 1 1
  | 163 => g J.toIndex true 2 1
  | 164 => g J.toIndex true 3 1
  | 165 => g J.toIndex true 4 1
  | 166 => g J.toIndex true 5 1
  | 167 => g J.toIndex true 6 1
  | 168 => omitAt J.toIndex false 0 1 2
  | 169 => g J.toIndex true 1 2
  | 170 => g J.toIndex true 2 2
  | 171 => g J.toIndex true 3 2
  | 172 => g J.toIndex true 4 2
  | 173 => g J.toIndex true 5 2
  | 174 => g J.toIndex true 6 2
  | 175 => omitAt J.toIndex false 0 1 3
  | 176 => g J.toIndex true 1 3
  | 177 => g J.toIndex true 2 3
  | 178 => g J.toIndex true 3 3
  | 179 => g J.toIndex true 4 3
  | 180 => g J.toIndex true 5 3
  | 181 => g J.toIndex true 6 3
  | 182 => omitAt J.toIndex false 0 1 7
  | 183 => g J.toIndex true 1 7
  | 184 => g J.toIndex true 2 7
  | 185 => g J.toIndex true 3 7
  | 186 => g J.toIndex true 4 7
  | 187 => g J.toIndex true 5 7
  | 188 => g J.toIndex true 6 7
  | 189 => omitAt J.toIndex false 0 2 0
  | 190 => omitAt J.toIndex false 0 2 1
  | 191 => omitAt J.toIndex false 0 2 2
  | 192 => omitAt J.toIndex false 0 2 3
  | 193 => omitAt J.toIndex false 0 2 7
  | 194 => omitAt J.toIndex false 0 3 0
  | 195 => omitAt J.toIndex false 0 3 1
  | 196 => omitAt J.toIndex false 0 3 2
  | 197 => omitAt J.toIndex false 0 3 3
  | 198 => omitAt J.toIndex false 0 3 7
  | 199 => omitAt J.toIndex false 0 4 0
  | 200 => omitAt J.toIndex false 0 4 1
  | 201 => omitAt J.toIndex false 0 4 2
  | 202 => omitAt J.toIndex false 0 4 3
  | 203 => omitAt J.toIndex false 0 4 7
  | 204 => omitAt J.toIndex false 0 5 0
  | 205 => omitAt J.toIndex false 0 5 1
  | 206 => omitAt J.toIndex false 0 5 2
  | 207 => omitAt J.toIndex false 0 5 3
  | 208 => omitAt J.toIndex false 0 5 7
  | 209 => omitAt J.toIndex false 0 6 0
  | 210 => omitAt J.toIndex false 0 6 1
  | 211 => omitAt J.toIndex false 0 6 2
  | 212 => omitAt J.toIndex false 0 6 3
  | 213 => omitAt J.toIndex false 0 6 7
  | 214 => omitAt J.toIndex false 0 7 0
  | 215 => omitAt J.toIndex false 0 7 1
  | 216 => omitAt J.toIndex false 0 7 2
  | 217 => omitAt J.toIndex false 0 7 3
  | 218 => omitAt J.toIndex false 0 7 7
  | 219 => omitAt J.toIndex false 0 8 0
  | 220 => omitAt J.toIndex false 0 8 1
  | 221 => omitAt J.toIndex false 0 8 2
  | 222 => omitAt J.toIndex false 0 8 3
  | 223 => omitAt J.toIndex false 0 8 7
  | 224 => J.r false 1 = 0
  | 225 => J.r false 1 = 1
  | 226 => J.r false 1 = 2
  | 227 => J.r false 1 = 3
  | 228 => J.r false 1 = 7
  | 229 => ph J.toIndex false 1 0
  | 230 => ph J.toIndex false 1 1
  | 231 => ph J.toIndex false 1 2
  | 232 => ph J.toIndex false 1 3
  | 233 => omitAt J.toIndex false 1 0 0
  | 234 => omitAt J.toIndex false 1 0 1
  | 235 => omitAt J.toIndex false 1 0 2
  | 236 => omitAt J.toIndex false 1 0 3
  | 237 => omitAt J.toIndex false 1 0 7
  | 238 => omitAt J.toIndex false 1 2 0
  | 239 => omitAt J.toIndex false 1 2 1
  | 240 => omitAt J.toIndex false 1 2 2
  | 241 => omitAt J.toIndex false 1 2 3
  | 242 => omitAt J.toIndex false 1 2 7
  | 243 => omitAt J.toIndex false 1 3 0
  | 244 => omitAt J.toIndex false 1 3 1
  | 245 => omitAt J.toIndex false 1 3 2
  | 246 => omitAt J.toIndex false 1 3 3
  | 247 => omitAt J.toIndex false 1 3 7
  | 248 => omitAt J.toIndex false 1 4 0
  | 249 => omitAt J.toIndex false 1 4 1
  | 250 => omitAt J.toIndex false 1 4 2
  | 251 => omitAt J.toIndex false 1 4 3
  | 252 => omitAt J.toIndex false 1 4 7
  | 253 => omitAt J.toIndex false 1 5 0
  | 254 => omitAt J.toIndex false 1 5 1
  | 255 => omitAt J.toIndex false 1 5 2
  | 256 => omitAt J.toIndex false 1 5 3
  | 257 => omitAt J.toIndex false 1 5 7
  | 258 => omitAt J.toIndex false 1 6 0
  | 259 => omitAt J.toIndex false 1 6 1
  | 260 => omitAt J.toIndex false 1 6 2
  | 261 => omitAt J.toIndex false 1 6 3
  | 262 => omitAt J.toIndex false 1 6 7
  | 263 => omitAt J.toIndex false 1 7 0
  | 264 => omitAt J.toIndex false 1 7 1
  | 265 => omitAt J.toIndex false 1 7 2
  | 266 => omitAt J.toIndex false 1 7 3
  | 267 => omitAt J.toIndex false 1 7 7
  | 268 => omitAt J.toIndex false 1 8 0
  | 269 => omitAt J.toIndex false 1 8 1
  | 270 => omitAt J.toIndex false 1 8 2
  | 271 => omitAt J.toIndex false 1 8 3
  | 272 => omitAt J.toIndex false 1 8 7
  | 273 => J.r false 2 = 0
  | 274 => J.r false 2 = 1
  | 275 => J.r false 2 = 2
  | 276 => J.r false 2 = 3
  | 277 => J.r false 2 = 7
  | 278 => ph J.toIndex false 2 0
  | 279 => ph J.toIndex false 2 1
  | 280 => ph J.toIndex false 2 2
  | 281 => ph J.toIndex false 2 3
  | 282 => omitAt J.toIndex false 2 0 0
  | 283 => omitAt J.toIndex false 2 0 1
  | 284 => omitAt J.toIndex false 2 0 2
  | 285 => omitAt J.toIndex false 2 0 3
  | 286 => omitAt J.toIndex false 2 0 7
  | 287 => omitAt J.toIndex false 2 1 0
  | 288 => omitAt J.toIndex false 2 1 1
  | 289 => omitAt J.toIndex false 2 1 2
  | 290 => omitAt J.toIndex false 2 1 3
  | 291 => omitAt J.toIndex false 2 1 7
  | 292 => omitAt J.toIndex false 2 3 0
  | 293 => omitAt J.toIndex false 2 3 1
  | 294 => omitAt J.toIndex false 2 3 2
  | 295 => omitAt J.toIndex false 2 3 3
  | 296 => omitAt J.toIndex false 2 3 7
  | 297 => omitAt J.toIndex false 2 4 0
  | 298 => omitAt J.toIndex false 2 4 1
  | 299 => omitAt J.toIndex false 2 4 2
  | 300 => omitAt J.toIndex false 2 4 3
  | 301 => omitAt J.toIndex false 2 4 7
  | 302 => omitAt J.toIndex false 2 5 0
  | 303 => omitAt J.toIndex false 2 5 1
  | 304 => omitAt J.toIndex false 2 5 2
  | 305 => omitAt J.toIndex false 2 5 3
  | 306 => omitAt J.toIndex false 2 5 7
  | 307 => omitAt J.toIndex false 2 6 0
  | 308 => omitAt J.toIndex false 2 6 1
  | 309 => omitAt J.toIndex false 2 6 2
  | 310 => omitAt J.toIndex false 2 6 3
  | 311 => omitAt J.toIndex false 2 6 7
  | 312 => omitAt J.toIndex false 2 7 0
  | 313 => omitAt J.toIndex false 2 7 1
  | 314 => omitAt J.toIndex false 2 7 2
  | 315 => omitAt J.toIndex false 2 7 3
  | 316 => omitAt J.toIndex false 2 7 7
  | 317 => omitAt J.toIndex false 2 8 0
  | 318 => omitAt J.toIndex false 2 8 1
  | 319 => omitAt J.toIndex false 2 8 2
  | 320 => omitAt J.toIndex false 2 8 3
  | 321 => omitAt J.toIndex false 2 8 7
  | 322 => J.r false 3 = 0
  | 323 => J.r false 3 = 1
  | 324 => J.r false 3 = 2
  | 325 => J.r false 3 = 3
  | 326 => J.r false 3 = 7
  | 327 => ph J.toIndex false 3 0
  | 328 => ph J.toIndex false 3 1
  | 329 => ph J.toIndex false 3 2
  | 330 => ph J.toIndex false 3 3
  | 331 => omitAt J.toIndex false 3 0 0
  | 332 => omitAt J.toIndex false 3 0 1
  | 333 => omitAt J.toIndex false 3 0 2
  | 334 => omitAt J.toIndex false 3 0 3
  | 335 => omitAt J.toIndex false 3 0 7
  | 336 => omitAt J.toIndex false 3 1 0
  | 337 => omitAt J.toIndex false 3 1 1
  | 338 => omitAt J.toIndex false 3 1 2
  | 339 => omitAt J.toIndex false 3 1 3
  | 340 => omitAt J.toIndex false 3 1 7
  | 341 => omitAt J.toIndex false 3 2 0
  | 342 => omitAt J.toIndex false 3 2 1
  | 343 => omitAt J.toIndex false 3 2 2
  | 344 => omitAt J.toIndex false 3 2 3
  | 345 => omitAt J.toIndex false 3 2 7
  | 346 => omitAt J.toIndex false 3 4 0
  | 347 => omitAt J.toIndex false 3 4 1
  | 348 => omitAt J.toIndex false 3 4 2
  | 349 => omitAt J.toIndex false 3 4 3
  | 350 => omitAt J.toIndex false 3 4 7
  | 351 => omitAt J.toIndex false 3 5 0
  | 352 => omitAt J.toIndex false 3 5 1
  | 353 => omitAt J.toIndex false 3 5 2
  | 354 => omitAt J.toIndex false 3 5 3
  | 355 => omitAt J.toIndex false 3 5 7
  | 356 => omitAt J.toIndex false 3 6 0
  | 357 => omitAt J.toIndex false 3 6 1
  | 358 => omitAt J.toIndex false 3 6 2
  | 359 => omitAt J.toIndex false 3 6 3
  | 360 => omitAt J.toIndex false 3 6 7
  | 361 => omitAt J.toIndex false 3 7 0
  | 362 => omitAt J.toIndex false 3 7 1
  | 363 => omitAt J.toIndex false 3 7 2
  | 364 => omitAt J.toIndex false 3 7 3
  | 365 => omitAt J.toIndex false 3 7 7
  | 366 => omitAt J.toIndex false 3 8 0
  | 367 => omitAt J.toIndex false 3 8 1
  | 368 => omitAt J.toIndex false 3 8 2
  | 369 => omitAt J.toIndex false 3 8 3
  | 370 => omitAt J.toIndex false 3 8 7
  | 371 => J.r false 4 = 0
  | 372 => J.r false 4 = 1
  | 373 => J.r false 4 = 2
  | 374 => J.r false 4 = 3
  | 375 => J.r false 4 = 7
  | 376 => ph J.toIndex false 4 0
  | 377 => ph J.toIndex false 4 1
  | 378 => ph J.toIndex false 4 2
  | 379 => ph J.toIndex false 4 3
  | 380 => omitAt J.toIndex false 4 0 0
  | 381 => omitAt J.toIndex false 4 0 1
  | 382 => omitAt J.toIndex false 4 0 2
  | 383 => omitAt J.toIndex false 4 0 3
  | 384 => omitAt J.toIndex false 4 0 7
  | 385 => omitAt J.toIndex false 4 1 0
  | 386 => omitAt J.toIndex false 4 1 1
  | 387 => omitAt J.toIndex false 4 1 2
  | 388 => omitAt J.toIndex false 4 1 3
  | 389 => omitAt J.toIndex false 4 1 7
  | 390 => omitAt J.toIndex false 4 2 0
  | 391 => omitAt J.toIndex false 4 2 1
  | 392 => omitAt J.toIndex false 4 2 2
  | 393 => omitAt J.toIndex false 4 2 3
  | 394 => omitAt J.toIndex false 4 2 7
  | 395 => omitAt J.toIndex false 4 3 0
  | 396 => omitAt J.toIndex false 4 3 1
  | 397 => omitAt J.toIndex false 4 3 2
  | 398 => omitAt J.toIndex false 4 3 3
  | 399 => omitAt J.toIndex false 4 3 7
  | 400 => omitAt J.toIndex false 4 5 0
  | 401 => omitAt J.toIndex false 4 5 1
  | 402 => omitAt J.toIndex false 4 5 2
  | 403 => omitAt J.toIndex false 4 5 3
  | 404 => omitAt J.toIndex false 4 5 7
  | 405 => omitAt J.toIndex false 4 6 0
  | 406 => omitAt J.toIndex false 4 6 1
  | 407 => omitAt J.toIndex false 4 6 2
  | 408 => omitAt J.toIndex false 4 6 3
  | 409 => omitAt J.toIndex false 4 6 7
  | 410 => omitAt J.toIndex false 4 7 0
  | 411 => omitAt J.toIndex false 4 7 1
  | 412 => omitAt J.toIndex false 4 7 2
  | 413 => omitAt J.toIndex false 4 7 3
  | 414 => omitAt J.toIndex false 4 7 7
  | 415 => omitAt J.toIndex false 4 8 0
  | 416 => omitAt J.toIndex false 4 8 1
  | 417 => omitAt J.toIndex false 4 8 2
  | 418 => omitAt J.toIndex false 4 8 3
  | 419 => omitAt J.toIndex false 4 8 7
  | 420 => J.r false 5 = 0
  | 421 => J.r false 5 = 1
  | 422 => J.r false 5 = 2
  | 423 => J.r false 5 = 3
  | 424 => J.r false 5 = 7
  | 425 => ph J.toIndex false 5 0
  | 426 => ph J.toIndex false 5 1
  | 427 => ph J.toIndex false 5 2
  | 428 => ph J.toIndex false 5 3
  | 429 => omitAt J.toIndex false 5 0 0
  | 430 => omitAt J.toIndex false 5 0 1
  | 431 => omitAt J.toIndex false 5 0 2
  | 432 => omitAt J.toIndex false 5 0 3
  | 433 => omitAt J.toIndex false 5 0 7
  | 434 => omitAt J.toIndex false 5 1 0
  | 435 => omitAt J.toIndex false 5 1 1
  | 436 => omitAt J.toIndex false 5 1 2
  | 437 => omitAt J.toIndex false 5 1 3
  | 438 => omitAt J.toIndex false 5 1 7
  | 439 => omitAt J.toIndex false 5 2 0
  | 440 => omitAt J.toIndex false 5 2 1
  | 441 => omitAt J.toIndex false 5 2 2
  | 442 => omitAt J.toIndex false 5 2 3
  | 443 => omitAt J.toIndex false 5 2 7
  | 444 => omitAt J.toIndex false 5 3 0
  | 445 => omitAt J.toIndex false 5 3 1
  | 446 => omitAt J.toIndex false 5 3 2
  | 447 => omitAt J.toIndex false 5 3 3
  | 448 => omitAt J.toIndex false 5 3 7
  | 449 => omitAt J.toIndex false 5 4 0
  | 450 => omitAt J.toIndex false 5 4 1
  | 451 => omitAt J.toIndex false 5 4 2
  | 452 => omitAt J.toIndex false 5 4 3
  | 453 => omitAt J.toIndex false 5 4 7
  | 454 => omitAt J.toIndex false 5 6 0
  | 455 => omitAt J.toIndex false 5 6 1
  | 456 => omitAt J.toIndex false 5 6 2
  | 457 => omitAt J.toIndex false 5 6 3
  | 458 => omitAt J.toIndex false 5 6 7
  | 459 => omitAt J.toIndex false 5 7 0
  | 460 => omitAt J.toIndex false 5 7 1
  | 461 => omitAt J.toIndex false 5 7 2
  | 462 => omitAt J.toIndex false 5 7 3
  | 463 => omitAt J.toIndex false 5 7 7
  | 464 => omitAt J.toIndex false 5 8 0
  | 465 => omitAt J.toIndex false 5 8 1
  | 466 => omitAt J.toIndex false 5 8 2
  | 467 => omitAt J.toIndex false 5 8 3
  | 468 => omitAt J.toIndex false 5 8 7
  | 469 => J.r false 6 = 0
  | 470 => J.r false 6 = 1
  | 471 => J.r false 6 = 2
  | 472 => J.r false 6 = 3
  | 473 => J.r false 6 = 7
  | 474 => ph J.toIndex false 6 0
  | 475 => ph J.toIndex false 6 1
  | 476 => ph J.toIndex false 6 2
  | 477 => ph J.toIndex false 6 3
  | 478 => targeted J.toIndex false 6 0 0
  | 479 => targeted J.toIndex false 6 0 1
  | 480 => targeted J.toIndex false 6 0 2
  | 481 => targeted J.toIndex false 6 0 3
  | 482 => targeted J.toIndex false 6 0 7
  | 483 => g J.toIndex true 0 4
  | 484 => targeted J.toIndex false 6 1 0
  | 485 => targeted J.toIndex false 6 1 1
  | 486 => targeted J.toIndex false 6 1 2
  | 487 => targeted J.toIndex false 6 1 3
  | 488 => targeted J.toIndex false 6 1 7
  | 489 => g J.toIndex true 1 4
  | 490 => targeted J.toIndex false 6 2 0
  | 491 => targeted J.toIndex false 6 2 1
  | 492 => targeted J.toIndex false 6 2 2
  | 493 => targeted J.toIndex false 6 2 3
  | 494 => targeted J.toIndex false 6 2 7
  | 495 => g J.toIndex true 2 4
  | 496 => targeted J.toIndex false 6 3 0
  | 497 => targeted J.toIndex false 6 3 1
  | 498 => targeted J.toIndex false 6 3 2
  | 499 => targeted J.toIndex false 6 3 3
  | 500 => targeted J.toIndex false 6 3 7
  | 501 => g J.toIndex true 3 4
  | 502 => targeted J.toIndex false 6 4 0
  | 503 => targeted J.toIndex false 6 4 1
  | 504 => targeted J.toIndex false 6 4 2
  | 505 => targeted J.toIndex false 6 4 3
  | 506 => targeted J.toIndex false 6 4 7
  | 507 => g J.toIndex true 4 4
  | 508 => targeted J.toIndex false 6 5 0
  | 509 => targeted J.toIndex false 6 5 1
  | 510 => targeted J.toIndex false 6 5 2
  | 511 => targeted J.toIndex false 6 5 3
  | 512 => targeted J.toIndex false 6 5 7
  | 513 => g J.toIndex true 5 4
  | 514 => targeted J.toIndex false 6 6 0
  | 515 => targeted J.toIndex false 6 6 1
  | 516 => targeted J.toIndex false 6 6 2
  | 517 => targeted J.toIndex false 6 6 3
  | 518 => targeted J.toIndex false 6 6 7
  | 519 => g J.toIndex true 6 4
  | 520 => own J.toIndex false 6 0
  | 521 => omitAt J.toIndex false 6 0 0
  | 522 => omitAt J.toIndex false 6 0 1
  | 523 => omitAt J.toIndex false 6 0 2
  | 524 => omitAt J.toIndex false 6 0 3
  | 525 => omitAt J.toIndex false 6 0 7
  | 526 => own J.toIndex false 6 1
  | 527 => omitAt J.toIndex false 6 1 0
  | 528 => omitAt J.toIndex false 6 1 1
  | 529 => omitAt J.toIndex false 6 1 2
  | 530 => omitAt J.toIndex false 6 1 3
  | 531 => omitAt J.toIndex false 6 1 7
  | 532 => own J.toIndex false 6 2
  | 533 => omitAt J.toIndex false 6 2 0
  | 534 => omitAt J.toIndex false 6 2 1
  | 535 => omitAt J.toIndex false 6 2 2
  | 536 => omitAt J.toIndex false 6 2 3
  | 537 => omitAt J.toIndex false 6 2 7
  | 538 => own J.toIndex false 6 3
  | 539 => omitAt J.toIndex false 6 3 0
  | 540 => omitAt J.toIndex false 6 3 1
  | 541 => omitAt J.toIndex false 6 3 2
  | 542 => omitAt J.toIndex false 6 3 3
  | 543 => omitAt J.toIndex false 6 3 7
  | 544 => own J.toIndex false 6 4
  | 545 => omitAt J.toIndex false 6 4 0
  | 546 => omitAt J.toIndex false 6 4 1
  | 547 => omitAt J.toIndex false 6 4 2
  | 548 => omitAt J.toIndex false 6 4 3
  | 549 => omitAt J.toIndex false 6 4 7
  | 550 => own J.toIndex false 6 5
  | 551 => omitAt J.toIndex false 6 5 0
  | 552 => omitAt J.toIndex false 6 5 1
  | 553 => omitAt J.toIndex false 6 5 2
  | 554 => omitAt J.toIndex false 6 5 3
  | 555 => omitAt J.toIndex false 6 5 7
  | 556 => own J.toIndex false 6 7
  | 557 => omitAt J.toIndex false 6 7 0
  | 558 => omitAt J.toIndex false 6 7 1
  | 559 => omitAt J.toIndex false 6 7 2
  | 560 => omitAt J.toIndex false 6 7 3
  | 561 => omitAt J.toIndex false 6 7 7
  | 562 => own J.toIndex false 6 8
  | 563 => omitAt J.toIndex false 6 8 0
  | 564 => omitAt J.toIndex false 6 8 1
  | 565 => omitAt J.toIndex false 6 8 2
  | 566 => omitAt J.toIndex false 6 8 3
  | 567 => omitAt J.toIndex false 6 8 7
  | 568 => J.r false 7 = 0
  | 569 => J.r false 7 = 1
  | 570 => J.r false 7 = 2
  | 571 => J.r false 7 = 3
  | 572 => J.r false 7 = 7
  | 573 => ph J.toIndex false 7 0
  | 574 => ph J.toIndex false 7 1
  | 575 => ph J.toIndex false 7 2
  | 576 => ph J.toIndex false 7 3
  | 577 => targeted J.toIndex false 7 0 0
  | 578 => targeted J.toIndex false 7 0 1
  | 579 => targeted J.toIndex false 7 0 2
  | 580 => targeted J.toIndex false 7 0 3
  | 581 => targeted J.toIndex false 7 0 7
  | 582 => g J.toIndex true 0 5
  | 583 => targeted J.toIndex false 7 1 0
  | 584 => targeted J.toIndex false 7 1 1
  | 585 => targeted J.toIndex false 7 1 2
  | 586 => targeted J.toIndex false 7 1 3
  | 587 => targeted J.toIndex false 7 1 7
  | 588 => g J.toIndex true 1 5
  | 589 => targeted J.toIndex false 7 2 0
  | 590 => targeted J.toIndex false 7 2 1
  | 591 => targeted J.toIndex false 7 2 2
  | 592 => targeted J.toIndex false 7 2 3
  | 593 => targeted J.toIndex false 7 2 7
  | 594 => g J.toIndex true 2 5
  | 595 => targeted J.toIndex false 7 3 0
  | 596 => targeted J.toIndex false 7 3 1
  | 597 => targeted J.toIndex false 7 3 2
  | 598 => targeted J.toIndex false 7 3 3
  | 599 => targeted J.toIndex false 7 3 7
  | 600 => g J.toIndex true 3 5
  | 601 => targeted J.toIndex false 7 4 0
  | 602 => targeted J.toIndex false 7 4 1
  | 603 => targeted J.toIndex false 7 4 2
  | 604 => targeted J.toIndex false 7 4 3
  | 605 => targeted J.toIndex false 7 4 7
  | 606 => g J.toIndex true 4 5
  | 607 => targeted J.toIndex false 7 5 0
  | 608 => targeted J.toIndex false 7 5 1
  | 609 => targeted J.toIndex false 7 5 2
  | 610 => targeted J.toIndex false 7 5 3
  | 611 => targeted J.toIndex false 7 5 7
  | 612 => g J.toIndex true 5 5
  | 613 => targeted J.toIndex false 7 6 0
  | 614 => targeted J.toIndex false 7 6 1
  | 615 => targeted J.toIndex false 7 6 2
  | 616 => targeted J.toIndex false 7 6 3
  | 617 => targeted J.toIndex false 7 6 7
  | 618 => g J.toIndex true 6 5
  | 619 => own J.toIndex false 7 0
  | 620 => omitAt J.toIndex false 7 0 0
  | 621 => omitAt J.toIndex false 7 0 1
  | 622 => omitAt J.toIndex false 7 0 2
  | 623 => omitAt J.toIndex false 7 0 3
  | 624 => omitAt J.toIndex false 7 0 7
  | 625 => own J.toIndex false 7 1
  | 626 => omitAt J.toIndex false 7 1 0
  | 627 => omitAt J.toIndex false 7 1 1
  | 628 => omitAt J.toIndex false 7 1 2
  | 629 => omitAt J.toIndex false 7 1 3
  | 630 => omitAt J.toIndex false 7 1 7
  | 631 => own J.toIndex false 7 2
  | 632 => omitAt J.toIndex false 7 2 0
  | 633 => omitAt J.toIndex false 7 2 1
  | 634 => omitAt J.toIndex false 7 2 2
  | 635 => omitAt J.toIndex false 7 2 3
  | 636 => omitAt J.toIndex false 7 2 7
  | 637 => own J.toIndex false 7 3
  | 638 => omitAt J.toIndex false 7 3 0
  | 639 => omitAt J.toIndex false 7 3 1
  | 640 => omitAt J.toIndex false 7 3 2
  | 641 => omitAt J.toIndex false 7 3 3
  | 642 => omitAt J.toIndex false 7 3 7
  | 643 => own J.toIndex false 7 4
  | 644 => omitAt J.toIndex false 7 4 0
  | 645 => omitAt J.toIndex false 7 4 1
  | 646 => omitAt J.toIndex false 7 4 2
  | 647 => omitAt J.toIndex false 7 4 3
  | 648 => omitAt J.toIndex false 7 4 7
  | 649 => own J.toIndex false 7 5
  | 650 => omitAt J.toIndex false 7 5 0
  | 651 => omitAt J.toIndex false 7 5 1
  | 652 => omitAt J.toIndex false 7 5 2
  | 653 => omitAt J.toIndex false 7 5 3
  | 654 => omitAt J.toIndex false 7 5 7
  | 655 => own J.toIndex false 7 6
  | 656 => omitAt J.toIndex false 7 6 0
  | 657 => omitAt J.toIndex false 7 6 1
  | 658 => omitAt J.toIndex false 7 6 2
  | 659 => omitAt J.toIndex false 7 6 3
  | 660 => omitAt J.toIndex false 7 6 7
  | 661 => own J.toIndex false 7 8
  | 662 => omitAt J.toIndex false 7 8 0
  | 663 => omitAt J.toIndex false 7 8 1
  | 664 => omitAt J.toIndex false 7 8 2
  | 665 => omitAt J.toIndex false 7 8 3
  | 666 => omitAt J.toIndex false 7 8 7
  | 667 => J.r false 8 = 0
  | 668 => J.r false 8 = 1
  | 669 => J.r false 8 = 2
  | 670 => J.r false 8 = 3
  | 671 => J.r false 8 = 7
  | 672 => ph J.toIndex false 8 0
  | 673 => ph J.toIndex false 8 1
  | 674 => ph J.toIndex false 8 2
  | 675 => ph J.toIndex false 8 3
  | 676 => targeted J.toIndex false 8 0 0
  | 677 => targeted J.toIndex false 8 0 1
  | 678 => targeted J.toIndex false 8 0 2
  | 679 => targeted J.toIndex false 8 0 3
  | 680 => targeted J.toIndex false 8 0 7
  | 681 => g J.toIndex true 0 6
  | 682 => targeted J.toIndex false 8 1 0
  | 683 => targeted J.toIndex false 8 1 1
  | 684 => targeted J.toIndex false 8 1 2
  | 685 => targeted J.toIndex false 8 1 3
  | 686 => targeted J.toIndex false 8 1 7
  | 687 => g J.toIndex true 1 6
  | 688 => targeted J.toIndex false 8 2 0
  | 689 => targeted J.toIndex false 8 2 1
  | 690 => targeted J.toIndex false 8 2 2
  | 691 => targeted J.toIndex false 8 2 3
  | 692 => targeted J.toIndex false 8 2 7
  | 693 => g J.toIndex true 2 6
  | 694 => targeted J.toIndex false 8 3 0
  | 695 => targeted J.toIndex false 8 3 1
  | 696 => targeted J.toIndex false 8 3 2
  | 697 => targeted J.toIndex false 8 3 3
  | 698 => targeted J.toIndex false 8 3 7
  | 699 => g J.toIndex true 3 6
  | 700 => targeted J.toIndex false 8 4 0
  | 701 => targeted J.toIndex false 8 4 1
  | 702 => targeted J.toIndex false 8 4 2
  | 703 => targeted J.toIndex false 8 4 3
  | 704 => targeted J.toIndex false 8 4 7
  | 705 => g J.toIndex true 4 6
  | 706 => targeted J.toIndex false 8 5 0
  | 707 => targeted J.toIndex false 8 5 1
  | 708 => targeted J.toIndex false 8 5 2
  | 709 => targeted J.toIndex false 8 5 3
  | 710 => targeted J.toIndex false 8 5 7
  | 711 => g J.toIndex true 5 6
  | 712 => targeted J.toIndex false 8 6 0
  | 713 => targeted J.toIndex false 8 6 1
  | 714 => targeted J.toIndex false 8 6 2
  | 715 => targeted J.toIndex false 8 6 3
  | 716 => targeted J.toIndex false 8 6 7
  | 717 => g J.toIndex true 6 6
  | 718 => own J.toIndex false 8 0
  | 719 => omitAt J.toIndex false 8 0 0
  | 720 => omitAt J.toIndex false 8 0 1
  | 721 => omitAt J.toIndex false 8 0 2
  | 722 => omitAt J.toIndex false 8 0 3
  | 723 => omitAt J.toIndex false 8 0 7
  | 724 => own J.toIndex false 8 1
  | 725 => omitAt J.toIndex false 8 1 0
  | 726 => omitAt J.toIndex false 8 1 1
  | 727 => omitAt J.toIndex false 8 1 2
  | 728 => omitAt J.toIndex false 8 1 3
  | 729 => omitAt J.toIndex false 8 1 7
  | 730 => own J.toIndex false 8 2
  | 731 => omitAt J.toIndex false 8 2 0
  | 732 => omitAt J.toIndex false 8 2 1
  | 733 => omitAt J.toIndex false 8 2 2
  | 734 => omitAt J.toIndex false 8 2 3
  | 735 => omitAt J.toIndex false 8 2 7
  | 736 => own J.toIndex false 8 3
  | 737 => omitAt J.toIndex false 8 3 0
  | 738 => omitAt J.toIndex false 8 3 1
  | 739 => omitAt J.toIndex false 8 3 2
  | 740 => omitAt J.toIndex false 8 3 3
  | 741 => omitAt J.toIndex false 8 3 7
  | 742 => own J.toIndex false 8 4
  | 743 => omitAt J.toIndex false 8 4 0
  | 744 => omitAt J.toIndex false 8 4 1
  | 745 => omitAt J.toIndex false 8 4 2
  | 746 => omitAt J.toIndex false 8 4 3
  | 747 => omitAt J.toIndex false 8 4 7
  | 748 => own J.toIndex false 8 5
  | 749 => omitAt J.toIndex false 8 5 0
  | 750 => omitAt J.toIndex false 8 5 1
  | 751 => omitAt J.toIndex false 8 5 2
  | 752 => omitAt J.toIndex false 8 5 3
  | 753 => omitAt J.toIndex false 8 5 7
  | 754 => own J.toIndex false 8 6
  | 755 => omitAt J.toIndex false 8 6 0
  | 756 => omitAt J.toIndex false 8 6 1
  | 757 => omitAt J.toIndex false 8 6 2
  | 758 => omitAt J.toIndex false 8 6 3
  | 759 => omitAt J.toIndex false 8 6 7
  | 760 => own J.toIndex false 8 7
  | 761 => omitAt J.toIndex false 8 7 0
  | 762 => omitAt J.toIndex false 8 7 1
  | 763 => omitAt J.toIndex false 8 7 2
  | 764 => omitAt J.toIndex false 8 7 3
  | 765 => omitAt J.toIndex false 8 7 7
  | 766 => J.r true 0 = 0
  | 767 => J.r true 0 = 1
  | 768 => J.r true 0 = 2
  | 769 => J.r true 0 = 3
  | 770 => J.r true 0 = 4
  | 771 => J.r true 0 = 5
  | 772 => J.r true 0 = 6
  | 773 => ph J.toIndex true 0 0
  | 774 => ph J.toIndex true 0 1
  | 775 => ph J.toIndex true 0 2
  | 776 => ph J.toIndex true 0 3
  | 777 => pure J.toIndex true 0
  | 778 => pure J.toIndex true 1
  | 779 => pure J.toIndex true 2
  | 780 => pure J.toIndex true 3
  | 781 => omitAt J.toIndex true 0 1 0
  | 782 => omitAt J.toIndex true 0 1 1
  | 783 => omitAt J.toIndex true 0 1 2
  | 784 => omitAt J.toIndex true 0 1 3
  | 785 => omitAt J.toIndex true 0 1 4
  | 786 => omitAt J.toIndex true 0 1 5
  | 787 => omitAt J.toIndex true 0 1 6
  | 788 => omitAt J.toIndex true 0 2 0
  | 789 => omitAt J.toIndex true 0 2 1
  | 790 => omitAt J.toIndex true 0 2 2
  | 791 => omitAt J.toIndex true 0 2 3
  | 792 => omitAt J.toIndex true 0 2 4
  | 793 => omitAt J.toIndex true 0 2 5
  | 794 => omitAt J.toIndex true 0 2 6
  | 795 => omitAt J.toIndex true 0 3 0
  | 796 => omitAt J.toIndex true 0 3 1
  | 797 => omitAt J.toIndex true 0 3 2
  | 798 => omitAt J.toIndex true 0 3 3
  | 799 => omitAt J.toIndex true 0 3 4
  | 800 => omitAt J.toIndex true 0 3 5
  | 801 => omitAt J.toIndex true 0 3 6
  | 802 => omitAt J.toIndex true 0 4 0
  | 803 => omitAt J.toIndex true 0 4 1
  | 804 => omitAt J.toIndex true 0 4 2
  | 805 => omitAt J.toIndex true 0 4 3
  | 806 => omitAt J.toIndex true 0 4 4
  | 807 => omitAt J.toIndex true 0 4 5
  | 808 => omitAt J.toIndex true 0 4 6
  | 809 => omitAt J.toIndex true 0 5 0
  | 810 => omitAt J.toIndex true 0 5 1
  | 811 => omitAt J.toIndex true 0 5 2
  | 812 => omitAt J.toIndex true 0 5 3
  | 813 => omitAt J.toIndex true 0 5 4
  | 814 => omitAt J.toIndex true 0 5 5
  | 815 => omitAt J.toIndex true 0 5 6
  | 816 => omitAt J.toIndex true 0 6 0
  | 817 => omitAt J.toIndex true 0 6 1
  | 818 => omitAt J.toIndex true 0 6 2
  | 819 => omitAt J.toIndex true 0 6 3
  | 820 => omitAt J.toIndex true 0 6 4
  | 821 => omitAt J.toIndex true 0 6 5
  | 822 => omitAt J.toIndex true 0 6 6
  | 823 => J.r true 1 = 0
  | 824 => J.r true 1 = 1
  | 825 => J.r true 1 = 2
  | 826 => J.r true 1 = 3
  | 827 => J.r true 1 = 4
  | 828 => J.r true 1 = 5
  | 829 => J.r true 1 = 6
  | 830 => ph J.toIndex true 1 0
  | 831 => ph J.toIndex true 1 1
  | 832 => ph J.toIndex true 1 2
  | 833 => ph J.toIndex true 1 3
  | 834 => omitAt J.toIndex true 1 0 0
  | 835 => omitAt J.toIndex true 1 0 1
  | 836 => omitAt J.toIndex true 1 0 2
  | 837 => omitAt J.toIndex true 1 0 3
  | 838 => omitAt J.toIndex true 1 0 4
  | 839 => omitAt J.toIndex true 1 0 5
  | 840 => omitAt J.toIndex true 1 0 6
  | 841 => omitAt J.toIndex true 1 2 0
  | 842 => omitAt J.toIndex true 1 2 1
  | 843 => omitAt J.toIndex true 1 2 2
  | 844 => omitAt J.toIndex true 1 2 3
  | 845 => omitAt J.toIndex true 1 2 4
  | 846 => omitAt J.toIndex true 1 2 5
  | 847 => omitAt J.toIndex true 1 2 6
  | 848 => omitAt J.toIndex true 1 3 0
  | 849 => omitAt J.toIndex true 1 3 1
  | 850 => omitAt J.toIndex true 1 3 2
  | 851 => omitAt J.toIndex true 1 3 3
  | 852 => omitAt J.toIndex true 1 3 4
  | 853 => omitAt J.toIndex true 1 3 5
  | 854 => omitAt J.toIndex true 1 3 6
  | 855 => omitAt J.toIndex true 1 4 0
  | 856 => omitAt J.toIndex true 1 4 1
  | 857 => omitAt J.toIndex true 1 4 2
  | 858 => omitAt J.toIndex true 1 4 3
  | 859 => omitAt J.toIndex true 1 4 4
  | 860 => omitAt J.toIndex true 1 4 5
  | 861 => omitAt J.toIndex true 1 4 6
  | 862 => omitAt J.toIndex true 1 5 0
  | 863 => omitAt J.toIndex true 1 5 1
  | 864 => omitAt J.toIndex true 1 5 2
  | 865 => omitAt J.toIndex true 1 5 3
  | 866 => omitAt J.toIndex true 1 5 4
  | 867 => omitAt J.toIndex true 1 5 5
  | 868 => omitAt J.toIndex true 1 5 6
  | 869 => omitAt J.toIndex true 1 6 0
  | 870 => omitAt J.toIndex true 1 6 1
  | 871 => omitAt J.toIndex true 1 6 2
  | 872 => omitAt J.toIndex true 1 6 3
  | 873 => omitAt J.toIndex true 1 6 4
  | 874 => omitAt J.toIndex true 1 6 5
  | 875 => omitAt J.toIndex true 1 6 6
  | 876 => J.r true 2 = 0
  | 877 => J.r true 2 = 1
  | 878 => J.r true 2 = 2
  | 879 => J.r true 2 = 3
  | 880 => J.r true 2 = 4
  | 881 => J.r true 2 = 5
  | 882 => J.r true 2 = 6
  | 883 => ph J.toIndex true 2 0
  | 884 => ph J.toIndex true 2 1
  | 885 => ph J.toIndex true 2 2
  | 886 => ph J.toIndex true 2 3
  | 887 => omitAt J.toIndex true 2 0 0
  | 888 => omitAt J.toIndex true 2 0 1
  | 889 => omitAt J.toIndex true 2 0 2
  | 890 => omitAt J.toIndex true 2 0 3
  | 891 => omitAt J.toIndex true 2 0 4
  | 892 => omitAt J.toIndex true 2 0 5
  | 893 => omitAt J.toIndex true 2 0 6
  | 894 => omitAt J.toIndex true 2 1 0
  | 895 => omitAt J.toIndex true 2 1 1
  | 896 => omitAt J.toIndex true 2 1 2
  | 897 => omitAt J.toIndex true 2 1 3
  | 898 => omitAt J.toIndex true 2 1 4
  | 899 => omitAt J.toIndex true 2 1 5
  | 900 => omitAt J.toIndex true 2 1 6
  | 901 => omitAt J.toIndex true 2 3 0
  | 902 => omitAt J.toIndex true 2 3 1
  | 903 => omitAt J.toIndex true 2 3 2
  | 904 => omitAt J.toIndex true 2 3 3
  | 905 => omitAt J.toIndex true 2 3 4
  | 906 => omitAt J.toIndex true 2 3 5
  | 907 => omitAt J.toIndex true 2 3 6
  | 908 => omitAt J.toIndex true 2 4 0
  | 909 => omitAt J.toIndex true 2 4 1
  | 910 => omitAt J.toIndex true 2 4 2
  | 911 => omitAt J.toIndex true 2 4 3
  | 912 => omitAt J.toIndex true 2 4 4
  | 913 => omitAt J.toIndex true 2 4 5
  | 914 => omitAt J.toIndex true 2 4 6
  | 915 => omitAt J.toIndex true 2 5 0
  | 916 => omitAt J.toIndex true 2 5 1
  | 917 => omitAt J.toIndex true 2 5 2
  | 918 => omitAt J.toIndex true 2 5 3
  | 919 => omitAt J.toIndex true 2 5 4
  | 920 => omitAt J.toIndex true 2 5 5
  | 921 => omitAt J.toIndex true 2 5 6
  | 922 => omitAt J.toIndex true 2 6 0
  | 923 => omitAt J.toIndex true 2 6 1
  | 924 => omitAt J.toIndex true 2 6 2
  | 925 => omitAt J.toIndex true 2 6 3
  | 926 => omitAt J.toIndex true 2 6 4
  | 927 => omitAt J.toIndex true 2 6 5
  | 928 => omitAt J.toIndex true 2 6 6
  | 929 => J.r true 3 = 0
  | 930 => J.r true 3 = 1
  | 931 => J.r true 3 = 2
  | 932 => J.r true 3 = 3
  | 933 => J.r true 3 = 4
  | 934 => J.r true 3 = 5
  | 935 => J.r true 3 = 6
  | 936 => ph J.toIndex true 3 0
  | 937 => ph J.toIndex true 3 1
  | 938 => ph J.toIndex true 3 2
  | 939 => ph J.toIndex true 3 3
  | 940 => omitAt J.toIndex true 3 0 0
  | 941 => omitAt J.toIndex true 3 0 1
  | 942 => omitAt J.toIndex true 3 0 2
  | 943 => omitAt J.toIndex true 3 0 3
  | 944 => omitAt J.toIndex true 3 0 4
  | 945 => omitAt J.toIndex true 3 0 5
  | 946 => omitAt J.toIndex true 3 0 6
  | 947 => omitAt J.toIndex true 3 1 0
  | 948 => omitAt J.toIndex true 3 1 1
  | 949 => omitAt J.toIndex true 3 1 2
  | 950 => omitAt J.toIndex true 3 1 3
  | 951 => omitAt J.toIndex true 3 1 4
  | 952 => omitAt J.toIndex true 3 1 5
  | 953 => omitAt J.toIndex true 3 1 6
  | 954 => omitAt J.toIndex true 3 2 0
  | 955 => omitAt J.toIndex true 3 2 1
  | 956 => omitAt J.toIndex true 3 2 2
  | 957 => omitAt J.toIndex true 3 2 3
  | 958 => omitAt J.toIndex true 3 2 4
  | 959 => omitAt J.toIndex true 3 2 5
  | 960 => omitAt J.toIndex true 3 2 6
  | 961 => omitAt J.toIndex true 3 4 0
  | 962 => omitAt J.toIndex true 3 4 1
  | 963 => omitAt J.toIndex true 3 4 2
  | 964 => omitAt J.toIndex true 3 4 3
  | 965 => omitAt J.toIndex true 3 4 4
  | 966 => omitAt J.toIndex true 3 4 5
  | 967 => omitAt J.toIndex true 3 4 6
  | 968 => omitAt J.toIndex true 3 5 0
  | 969 => omitAt J.toIndex true 3 5 1
  | 970 => omitAt J.toIndex true 3 5 2
  | 971 => omitAt J.toIndex true 3 5 3
  | 972 => omitAt J.toIndex true 3 5 4
  | 973 => omitAt J.toIndex true 3 5 5
  | 974 => omitAt J.toIndex true 3 5 6
  | 975 => omitAt J.toIndex true 3 6 0
  | 976 => omitAt J.toIndex true 3 6 1
  | 977 => omitAt J.toIndex true 3 6 2
  | 978 => omitAt J.toIndex true 3 6 3
  | 979 => omitAt J.toIndex true 3 6 4
  | 980 => omitAt J.toIndex true 3 6 5
  | 981 => omitAt J.toIndex true 3 6 6
  | 982 => J.r true 4 = 0
  | 983 => J.r true 4 = 1
  | 984 => J.r true 4 = 2
  | 985 => J.r true 4 = 3
  | 986 => J.r true 4 = 4
  | 987 => J.r true 4 = 5
  | 988 => J.r true 4 = 6
  | 989 => ph J.toIndex true 4 0
  | 990 => ph J.toIndex true 4 1
  | 991 => ph J.toIndex true 4 2
  | 992 => ph J.toIndex true 4 3
  | 993 => omitAt J.toIndex true 4 0 0
  | 994 => omitAt J.toIndex true 4 0 1
  | 995 => omitAt J.toIndex true 4 0 2
  | 996 => omitAt J.toIndex true 4 0 3
  | 997 => omitAt J.toIndex true 4 0 4
  | 998 => omitAt J.toIndex true 4 0 5
  | 999 => omitAt J.toIndex true 4 0 6
  | 1000 => omitAt J.toIndex true 4 1 0
  | 1001 => omitAt J.toIndex true 4 1 1
  | 1002 => omitAt J.toIndex true 4 1 2
  | 1003 => omitAt J.toIndex true 4 1 3
  | 1004 => omitAt J.toIndex true 4 1 4
  | 1005 => omitAt J.toIndex true 4 1 5
  | 1006 => omitAt J.toIndex true 4 1 6
  | 1007 => omitAt J.toIndex true 4 2 0
  | 1008 => omitAt J.toIndex true 4 2 1
  | 1009 => omitAt J.toIndex true 4 2 2
  | 1010 => omitAt J.toIndex true 4 2 3
  | 1011 => omitAt J.toIndex true 4 2 4
  | 1012 => omitAt J.toIndex true 4 2 5
  | 1013 => omitAt J.toIndex true 4 2 6
  | 1014 => omitAt J.toIndex true 4 3 0
  | 1015 => omitAt J.toIndex true 4 3 1
  | 1016 => omitAt J.toIndex true 4 3 2
  | 1017 => omitAt J.toIndex true 4 3 3
  | 1018 => omitAt J.toIndex true 4 3 4
  | 1019 => omitAt J.toIndex true 4 3 5
  | 1020 => omitAt J.toIndex true 4 3 6
  | 1021 => omitAt J.toIndex true 4 5 0
  | 1022 => omitAt J.toIndex true 4 5 1
  | 1023 => omitAt J.toIndex true 4 5 2
  | 1024 => omitAt J.toIndex true 4 5 3
  | 1025 => omitAt J.toIndex true 4 5 4
  | 1026 => omitAt J.toIndex true 4 5 5
  | 1027 => omitAt J.toIndex true 4 5 6
  | 1028 => omitAt J.toIndex true 4 6 0
  | 1029 => omitAt J.toIndex true 4 6 1
  | 1030 => omitAt J.toIndex true 4 6 2
  | 1031 => omitAt J.toIndex true 4 6 3
  | 1032 => omitAt J.toIndex true 4 6 4
  | 1033 => omitAt J.toIndex true 4 6 5
  | 1034 => omitAt J.toIndex true 4 6 6
  | 1035 => J.r true 5 = 0
  | 1036 => J.r true 5 = 1
  | 1037 => J.r true 5 = 2
  | 1038 => J.r true 5 = 3
  | 1039 => J.r true 5 = 4
  | 1040 => J.r true 5 = 5
  | 1041 => J.r true 5 = 6
  | 1042 => ph J.toIndex true 5 0
  | 1043 => ph J.toIndex true 5 1
  | 1044 => ph J.toIndex true 5 2
  | 1045 => ph J.toIndex true 5 3
  | 1046 => omitAt J.toIndex true 5 0 0
  | 1047 => omitAt J.toIndex true 5 0 1
  | 1048 => omitAt J.toIndex true 5 0 2
  | 1049 => omitAt J.toIndex true 5 0 3
  | 1050 => omitAt J.toIndex true 5 0 4
  | 1051 => omitAt J.toIndex true 5 0 5
  | 1052 => omitAt J.toIndex true 5 0 6
  | 1053 => omitAt J.toIndex true 5 1 0
  | 1054 => omitAt J.toIndex true 5 1 1
  | 1055 => omitAt J.toIndex true 5 1 2
  | 1056 => omitAt J.toIndex true 5 1 3
  | 1057 => omitAt J.toIndex true 5 1 4
  | 1058 => omitAt J.toIndex true 5 1 5
  | 1059 => omitAt J.toIndex true 5 1 6
  | 1060 => omitAt J.toIndex true 5 2 0
  | 1061 => omitAt J.toIndex true 5 2 1
  | 1062 => omitAt J.toIndex true 5 2 2
  | 1063 => omitAt J.toIndex true 5 2 3
  | 1064 => omitAt J.toIndex true 5 2 4
  | 1065 => omitAt J.toIndex true 5 2 5
  | 1066 => omitAt J.toIndex true 5 2 6
  | 1067 => omitAt J.toIndex true 5 3 0
  | 1068 => omitAt J.toIndex true 5 3 1
  | 1069 => omitAt J.toIndex true 5 3 2
  | 1070 => omitAt J.toIndex true 5 3 3
  | 1071 => omitAt J.toIndex true 5 3 4
  | 1072 => omitAt J.toIndex true 5 3 5
  | 1073 => omitAt J.toIndex true 5 3 6
  | 1074 => omitAt J.toIndex true 5 4 0
  | 1075 => omitAt J.toIndex true 5 4 1
  | 1076 => omitAt J.toIndex true 5 4 2
  | 1077 => omitAt J.toIndex true 5 4 3
  | 1078 => omitAt J.toIndex true 5 4 4
  | 1079 => omitAt J.toIndex true 5 4 5
  | 1080 => omitAt J.toIndex true 5 4 6
  | 1081 => omitAt J.toIndex true 5 6 0
  | 1082 => omitAt J.toIndex true 5 6 1
  | 1083 => omitAt J.toIndex true 5 6 2
  | 1084 => omitAt J.toIndex true 5 6 3
  | 1085 => omitAt J.toIndex true 5 6 4
  | 1086 => omitAt J.toIndex true 5 6 5
  | 1087 => omitAt J.toIndex true 5 6 6
  | 1088 => J.r true 6 = 0
  | 1089 => J.r true 6 = 1
  | 1090 => J.r true 6 = 2
  | 1091 => J.r true 6 = 3
  | 1092 => J.r true 6 = 4
  | 1093 => J.r true 6 = 5
  | 1094 => J.r true 6 = 6
  | 1095 => ph J.toIndex true 6 0
  | 1096 => ph J.toIndex true 6 1
  | 1097 => ph J.toIndex true 6 2
  | 1098 => ph J.toIndex true 6 3
  | 1099 => targeted J.toIndex true 6 0 0
  | 1100 => targeted J.toIndex true 6 0 1
  | 1101 => targeted J.toIndex true 6 0 2
  | 1102 => targeted J.toIndex true 6 0 3
  | 1103 => targeted J.toIndex true 6 0 4
  | 1104 => targeted J.toIndex true 6 0 5
  | 1105 => targeted J.toIndex true 6 0 6
  | 1106 => targeted J.toIndex true 6 1 0
  | 1107 => targeted J.toIndex true 6 1 1
  | 1108 => targeted J.toIndex true 6 1 2
  | 1109 => targeted J.toIndex true 6 1 3
  | 1110 => targeted J.toIndex true 6 1 4
  | 1111 => targeted J.toIndex true 6 1 5
  | 1112 => targeted J.toIndex true 6 1 6
  | 1113 => targeted J.toIndex true 6 2 0
  | 1114 => targeted J.toIndex true 6 2 1
  | 1115 => targeted J.toIndex true 6 2 2
  | 1116 => targeted J.toIndex true 6 2 3
  | 1117 => targeted J.toIndex true 6 2 4
  | 1118 => targeted J.toIndex true 6 2 5
  | 1119 => targeted J.toIndex true 6 2 6
  | 1120 => targeted J.toIndex true 6 3 0
  | 1121 => targeted J.toIndex true 6 3 1
  | 1122 => targeted J.toIndex true 6 3 2
  | 1123 => targeted J.toIndex true 6 3 3
  | 1124 => targeted J.toIndex true 6 3 4
  | 1125 => targeted J.toIndex true 6 3 5
  | 1126 => targeted J.toIndex true 6 3 6
  | 1127 => targeted J.toIndex true 6 4 0
  | 1128 => targeted J.toIndex true 6 4 1
  | 1129 => targeted J.toIndex true 6 4 2
  | 1130 => targeted J.toIndex true 6 4 3
  | 1131 => targeted J.toIndex true 6 4 4
  | 1132 => targeted J.toIndex true 6 4 5
  | 1133 => targeted J.toIndex true 6 4 6
  | 1134 => targeted J.toIndex true 6 5 0
  | 1135 => targeted J.toIndex true 6 5 1
  | 1136 => targeted J.toIndex true 6 5 2
  | 1137 => targeted J.toIndex true 6 5 3
  | 1138 => targeted J.toIndex true 6 5 4
  | 1139 => targeted J.toIndex true 6 5 5
  | 1140 => targeted J.toIndex true 6 5 6
  | 1141 => targeted J.toIndex true 6 6 0
  | 1142 => targeted J.toIndex true 6 6 1
  | 1143 => targeted J.toIndex true 6 6 2
  | 1144 => targeted J.toIndex true 6 6 3
  | 1145 => targeted J.toIndex true 6 6 4
  | 1146 => targeted J.toIndex true 6 6 5
  | 1147 => targeted J.toIndex true 6 6 6
  | 1148 => targeted J.toIndex true 6 7 0
  | 1149 => targeted J.toIndex true 6 7 1
  | 1150 => targeted J.toIndex true 6 7 2
  | 1151 => targeted J.toIndex true 6 7 3
  | 1152 => targeted J.toIndex true 6 7 4
  | 1153 => targeted J.toIndex true 6 7 5
  | 1154 => targeted J.toIndex true 6 7 6
  | 1155 => targeted J.toIndex true 6 8 0
  | 1156 => targeted J.toIndex true 6 8 1
  | 1157 => targeted J.toIndex true 6 8 2
  | 1158 => targeted J.toIndex true 6 8 3
  | 1159 => targeted J.toIndex true 6 8 4
  | 1160 => targeted J.toIndex true 6 8 5
  | 1161 => targeted J.toIndex true 6 8 6
  | 1162 => own J.toIndex true 6 0
  | 1163 => omitAt J.toIndex true 6 0 0
  | 1164 => omitAt J.toIndex true 6 0 1
  | 1165 => omitAt J.toIndex true 6 0 2
  | 1166 => omitAt J.toIndex true 6 0 3
  | 1167 => omitAt J.toIndex true 6 0 4
  | 1168 => omitAt J.toIndex true 6 0 5
  | 1169 => omitAt J.toIndex true 6 0 6
  | 1170 => own J.toIndex true 6 1
  | 1171 => omitAt J.toIndex true 6 1 0
  | 1172 => omitAt J.toIndex true 6 1 1
  | 1173 => omitAt J.toIndex true 6 1 2
  | 1174 => omitAt J.toIndex true 6 1 3
  | 1175 => omitAt J.toIndex true 6 1 4
  | 1176 => omitAt J.toIndex true 6 1 5
  | 1177 => omitAt J.toIndex true 6 1 6
  | 1178 => own J.toIndex true 6 2
  | 1179 => omitAt J.toIndex true 6 2 0
  | 1180 => omitAt J.toIndex true 6 2 1
  | 1181 => omitAt J.toIndex true 6 2 2
  | 1182 => omitAt J.toIndex true 6 2 3
  | 1183 => omitAt J.toIndex true 6 2 4
  | 1184 => omitAt J.toIndex true 6 2 5
  | 1185 => omitAt J.toIndex true 6 2 6
  | 1186 => own J.toIndex true 6 3
  | 1187 => omitAt J.toIndex true 6 3 0
  | 1188 => omitAt J.toIndex true 6 3 1
  | 1189 => omitAt J.toIndex true 6 3 2
  | 1190 => omitAt J.toIndex true 6 3 3
  | 1191 => omitAt J.toIndex true 6 3 4
  | 1192 => omitAt J.toIndex true 6 3 5
  | 1193 => omitAt J.toIndex true 6 3 6
  | 1194 => own J.toIndex true 6 4
  | 1195 => omitAt J.toIndex true 6 4 0
  | 1196 => omitAt J.toIndex true 6 4 1
  | 1197 => omitAt J.toIndex true 6 4 2
  | 1198 => omitAt J.toIndex true 6 4 3
  | 1199 => omitAt J.toIndex true 6 4 4
  | 1200 => omitAt J.toIndex true 6 4 5
  | 1201 => omitAt J.toIndex true 6 4 6
  | 1202 => own J.toIndex true 6 5
  | 1203 => omitAt J.toIndex true 6 5 0
  | 1204 => omitAt J.toIndex true 6 5 1
  | 1205 => omitAt J.toIndex true 6 5 2
  | 1206 => omitAt J.toIndex true 6 5 3
  | 1207 => omitAt J.toIndex true 6 5 4
  | 1208 => omitAt J.toIndex true 6 5 5
  | 1209 => omitAt J.toIndex true 6 5 6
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

theorem cutPPPPPPP {P0 P1 P2 P3 P4 P5 P6 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6)) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPPP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutN {P0 : Prop} (bad : P0 → False) : ¬ P0 := by
  classical
  exact if a0 : P0 then (False.elim (bad a0)) else (let z := a0; z)

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : ¬ P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl z))

theorem cutNPPPPPPP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → False) : ¬ P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNP {P0 P1 P2 : Prop} (bad : P0 → P1 → ¬ P2 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))
theorem selected {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨6,3,1⟩ : Shape)) (d p r) (hp : p < (⟨6,3,1⟩ : Shape).n d) (h : J.r d p = r) : loc J.toIndex d p r := h ▸ J.localizes d p hp
theorem none0 {P : Nat → Prop} (some : ∃ r, (⟨6,3,1⟩ : Shape).allowed false r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 7) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 4 ∨ (7 ≤ r ∧ r < 8) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none1 {P : Nat → Prop} (some : ∃ r, (⟨6,3,1⟩ : Shape).allowed true r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) (h5 : ¬P 5) (h6 : ¬P 6) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 4 ∨ (4 ≤ r ∧ r < 7) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none2 {P : Nat → Prop} (some : ∃ r < 4, P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) : False := by
  obtain ⟨r,ok,yes⟩ := some
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> contradiction

end Cached8101.MT631Trace
