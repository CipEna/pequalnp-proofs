import PEqualNP.Research.L_meta_8101.L_meta_8101_PeerSevenDiagram
import PEqualNP.Research.L_meta_8101.L_meta_8101_ER711TraceInput
namespace Cached8101.ER711Trace
open PeerSeven
set_option maxRecDepth 8000
set_option linter.unusedVariables false
def value (D : Diagram) (n : Nat) : Prop :=
  if n < 224 then
    if n < 112 then
      if n < 56 then
        if n < 28 then
          if n < 14 then
            if n < 7 then
              if n < 4 then
                if n < 2 then
                  if n = 1 then 0∈D.adj 0 else False
                else
                  if n < 3 then
                    if n = 2 then 1∈D.adj 0 else False
                  else
                    if n = 3 then 2∈D.adj 0 else False
              else
                if n < 5 then
                  if n = 4 then 3∈D.adj 0 else False
                else
                  if n < 6 then
                    if n = 5 then 4∈D.adj 0 else False
                  else
                    if n = 6 then 5∈D.adj 0 else False
            else
              if n < 10 then
                if n < 8 then
                  if n = 7 then 6∈D.adj 0 else False
                else
                  if n < 9 then
                    if n = 8 then 7∈D.adj 0 else False
                  else
                    if n = 9 then 0∈D.adj 1 else False
              else
                if n < 12 then
                  if n < 11 then
                    if n = 10 then 1∈D.adj 1 else False
                  else
                    if n = 11 then 2∈D.adj 1 else False
                else
                  if n < 13 then
                    if n = 12 then 3∈D.adj 1 else False
                  else
                    if n = 13 then 4∈D.adj 1 else False
          else
            if n < 21 then
              if n < 17 then
                if n < 15 then
                  if n = 14 then 5∈D.adj 1 else False
                else
                  if n < 16 then
                    if n = 15 then 6∈D.adj 1 else False
                  else
                    if n = 16 then 7∈D.adj 1 else False
              else
                if n < 19 then
                  if n < 18 then
                    if n = 17 then 0∈D.adj 2 else False
                  else
                    if n = 18 then 1∈D.adj 2 else False
                else
                  if n < 20 then
                    if n = 19 then 2∈D.adj 2 else False
                  else
                    if n = 20 then 3∈D.adj 2 else False
            else
              if n < 24 then
                if n < 22 then
                  if n = 21 then 4∈D.adj 2 else False
                else
                  if n < 23 then
                    if n = 22 then 5∈D.adj 2 else False
                  else
                    if n = 23 then 6∈D.adj 2 else False
              else
                if n < 26 then
                  if n < 25 then
                    if n = 24 then 7∈D.adj 2 else False
                  else
                    if n = 25 then 0∈D.adj 3 else False
                else
                  if n < 27 then
                    if n = 26 then 1∈D.adj 3 else False
                  else
                    if n = 27 then 2∈D.adj 3 else False
        else
          if n < 42 then
            if n < 35 then
              if n < 31 then
                if n < 29 then
                  if n = 28 then 3∈D.adj 3 else False
                else
                  if n < 30 then
                    if n = 29 then 4∈D.adj 3 else False
                  else
                    if n = 30 then 5∈D.adj 3 else False
              else
                if n < 33 then
                  if n < 32 then
                    if n = 31 then 6∈D.adj 3 else False
                  else
                    if n = 32 then 7∈D.adj 3 else False
                else
                  if n < 34 then
                    if n = 33 then 0∈D.adj 4 else False
                  else
                    if n = 34 then 1∈D.adj 4 else False
            else
              if n < 38 then
                if n < 36 then
                  if n = 35 then 2∈D.adj 4 else False
                else
                  if n < 37 then
                    if n = 36 then 3∈D.adj 4 else False
                  else
                    if n = 37 then 4∈D.adj 4 else False
              else
                if n < 40 then
                  if n < 39 then
                    if n = 38 then 5∈D.adj 4 else False
                  else
                    if n = 39 then 6∈D.adj 4 else False
                else
                  if n < 41 then
                    if n = 40 then 7∈D.adj 4 else False
                  else
                    if n = 41 then 0∈D.adj 5 else False
          else
            if n < 49 then
              if n < 45 then
                if n < 43 then
                  if n = 42 then 1∈D.adj 5 else False
                else
                  if n < 44 then
                    if n = 43 then 2∈D.adj 5 else False
                  else
                    if n = 44 then 3∈D.adj 5 else False
              else
                if n < 47 then
                  if n < 46 then
                    if n = 45 then 4∈D.adj 5 else False
                  else
                    if n = 46 then 5∈D.adj 5 else False
                else
                  if n < 48 then
                    if n = 47 then 6∈D.adj 5 else False
                  else
                    if n = 48 then 7∈D.adj 5 else False
            else
              if n < 52 then
                if n < 50 then
                  if n = 49 then 0∈D.adj 6 else False
                else
                  if n < 51 then
                    if n = 50 then 1∈D.adj 6 else False
                  else
                    if n = 51 then 2∈D.adj 6 else False
              else
                if n < 54 then
                  if n < 53 then
                    if n = 52 then 3∈D.adj 6 else False
                  else
                    if n = 53 then 4∈D.adj 6 else False
                else
                  if n < 55 then
                    if n = 54 then 5∈D.adj 6 else False
                  else
                    if n = 55 then 6∈D.adj 6 else False
      else
        if n < 84 then
          if n < 70 then
            if n < 63 then
              if n < 59 then
                if n < 57 then
                  if n = 56 then 7∈D.adj 6 else False
                else
                  if n < 58 then
                    if n = 57 then 0∈D.adj 7 else False
                  else
                    if n = 58 then 1∈D.adj 7 else False
              else
                if n < 61 then
                  if n < 60 then
                    if n = 59 then 2∈D.adj 7 else False
                  else
                    if n = 60 then 3∈D.adj 7 else False
                else
                  if n < 62 then
                    if n = 61 then 4∈D.adj 7 else False
                  else
                    if n = 62 then 5∈D.adj 7 else False
            else
              if n < 66 then
                if n < 64 then
                  if n = 63 then 6∈D.adj 7 else False
                else
                  if n < 65 then
                    if n = 64 then 7∈D.adj 7 else False
                  else
                    if n = 65 then 0∈D.adj 8 else False
              else
                if n < 68 then
                  if n < 67 then
                    if n = 66 then 1∈D.adj 8 else False
                  else
                    if n = 67 then 2∈D.adj 8 else False
                else
                  if n < 69 then
                    if n = 68 then 3∈D.adj 8 else False
                  else
                    if n = 69 then 4∈D.adj 8 else False
          else
            if n < 77 then
              if n < 73 then
                if n < 71 then
                  if n = 70 then 5∈D.adj 8 else False
                else
                  if n < 72 then
                    if n = 71 then 6∈D.adj 8 else False
                  else
                    if n = 72 then 7∈D.adj 8 else False
              else
                if n < 75 then
                  if n < 74 then
                    if n = 73 then 0∈D.adj 9 else False
                  else
                    if n = 74 then 1∈D.adj 9 else False
                else
                  if n < 76 then
                    if n = 75 then 2∈D.adj 9 else False
                  else
                    if n = 76 then 3∈D.adj 9 else False
            else
              if n < 80 then
                if n < 78 then
                  if n = 77 then 4∈D.adj 9 else False
                else
                  if n < 79 then
                    if n = 78 then 5∈D.adj 9 else False
                  else
                    if n = 79 then 6∈D.adj 9 else False
              else
                if n < 82 then
                  if n < 81 then
                    if n = 80 then 7∈D.adj 9 else False
                  else
                    if n = 81 then 0∈D.adj 10 else False
                else
                  if n < 83 then
                    if n = 82 then 1∈D.adj 10 else False
                  else
                    if n = 83 then 2∈D.adj 10 else False
        else
          if n < 98 then
            if n < 91 then
              if n < 87 then
                if n < 85 then
                  if n = 84 then 3∈D.adj 10 else False
                else
                  if n < 86 then
                    if n = 85 then 4∈D.adj 10 else False
                  else
                    if n = 86 then 5∈D.adj 10 else False
              else
                if n < 89 then
                  if n < 88 then
                    if n = 87 then 6∈D.adj 10 else False
                  else
                    if n = 88 then 7∈D.adj 10 else False
                else
                  if n < 90 then
                    if n = 89 then 0∈D.hold 0 else False
                  else
                    if n = 90 then 1∈D.hold 0 else False
            else
              if n < 94 then
                if n < 92 then
                  if n = 91 then 2∈D.hold 0 else False
                else
                  if n < 93 then
                    if n = 92 then 3∈D.hold 0 else False
                  else
                    if n = 93 then 4∈D.hold 0 else False
              else
                if n < 96 then
                  if n < 95 then
                    if n = 94 then 5∈D.hold 0 else False
                  else
                    if n = 95 then 6∈D.hold 0 else False
                else
                  if n < 97 then
                    if n = 96 then 7∈D.hold 0 else False
                  else
                    if n = 97 then 0∈D.hold 1 else False
          else
            if n < 105 then
              if n < 101 then
                if n < 99 then
                  if n = 98 then 1∈D.hold 1 else False
                else
                  if n < 100 then
                    if n = 99 then 2∈D.hold 1 else False
                  else
                    if n = 100 then 3∈D.hold 1 else False
              else
                if n < 103 then
                  if n < 102 then
                    if n = 101 then 4∈D.hold 1 else False
                  else
                    if n = 102 then 5∈D.hold 1 else False
                else
                  if n < 104 then
                    if n = 103 then 6∈D.hold 1 else False
                  else
                    if n = 104 then 7∈D.hold 1 else False
            else
              if n < 108 then
                if n < 106 then
                  if n = 105 then 0∈D.hold 2 else False
                else
                  if n < 107 then
                    if n = 106 then 1∈D.hold 2 else False
                  else
                    if n = 107 then 2∈D.hold 2 else False
              else
                if n < 110 then
                  if n < 109 then
                    if n = 108 then 3∈D.hold 2 else False
                  else
                    if n = 109 then 4∈D.hold 2 else False
                else
                  if n < 111 then
                    if n = 110 then 5∈D.hold 2 else False
                  else
                    if n = 111 then 6∈D.hold 2 else False
    else
      if n < 168 then
        if n < 140 then
          if n < 126 then
            if n < 119 then
              if n < 115 then
                if n < 113 then
                  if n = 112 then 7∈D.hold 2 else False
                else
                  if n < 114 then
                    if n = 113 then 0∈D.hold 3 else False
                  else
                    if n = 114 then 1∈D.hold 3 else False
              else
                if n < 117 then
                  if n < 116 then
                    if n = 115 then 2∈D.hold 3 else False
                  else
                    if n = 116 then 3∈D.hold 3 else False
                else
                  if n < 118 then
                    if n = 117 then 4∈D.hold 3 else False
                  else
                    if n = 118 then 5∈D.hold 3 else False
            else
              if n < 122 then
                if n < 120 then
                  if n = 119 then 6∈D.hold 3 else False
                else
                  if n < 121 then
                    if n = 120 then 7∈D.hold 3 else False
                  else
                    if n = 121 then 0∈D.miss 0 else False
              else
                if n < 124 then
                  if n < 123 then
                    if n = 122 then 1∈D.miss 0 else False
                  else
                    if n = 123 then 2∈D.miss 0 else False
                else
                  if n < 125 then
                    if n = 124 then 3∈D.miss 0 else False
                  else
                    if n = 125 then 4∈D.miss 0 else False
          else
            if n < 133 then
              if n < 129 then
                if n < 127 then
                  if n = 126 then 5∈D.miss 0 else False
                else
                  if n < 128 then
                    if n = 127 then 6∈D.miss 0 else False
                  else
                    if n = 128 then 7∈D.miss 0 else False
              else
                if n < 131 then
                  if n < 130 then
                    if n = 129 then 0∈D.miss 1 else False
                  else
                    if n = 130 then 1∈D.miss 1 else False
                else
                  if n < 132 then
                    if n = 131 then 2∈D.miss 1 else False
                  else
                    if n = 132 then 3∈D.miss 1 else False
            else
              if n < 136 then
                if n < 134 then
                  if n = 133 then 4∈D.miss 1 else False
                else
                  if n < 135 then
                    if n = 134 then 5∈D.miss 1 else False
                  else
                    if n = 135 then 6∈D.miss 1 else False
              else
                if n < 138 then
                  if n < 137 then
                    if n = 136 then 7∈D.miss 1 else False
                  else
                    if n = 137 then 0∈D.hold 4 else False
                else
                  if n < 139 then
                    if n = 138 then 0∈D.hold 5 else False
                  else
                    if n = 139 then hit D 0 1 0 else False
        else
          if n < 154 then
            if n < 147 then
              if n < 143 then
                if n < 141 then
                  if n = 140 then hit D 0 1 1 else False
                else
                  if n < 142 then
                    if n = 141 then hit D 0 1 2 else False
                  else
                    if n = 142 then hit D 0 1 3 else False
              else
                if n < 145 then
                  if n < 144 then
                    if n = 143 then extra D 0 1 0 else False
                  else
                    if n = 144 then 1∈D.hold 4 else False
                else
                  if n < 146 then
                    if n = 145 then extra D 0 1 1 else False
                  else
                    if n = 146 then 1∈D.hold 5 else False
            else
              if n < 150 then
                if n < 148 then
                  if n = 147 then hit D 0 2 0 else False
                else
                  if n < 149 then
                    if n = 148 then hit D 0 2 1 else False
                  else
                    if n = 149 then hit D 0 2 2 else False
              else
                if n < 152 then
                  if n < 151 then
                    if n = 150 then hit D 0 2 3 else False
                  else
                    if n = 151 then extra D 0 2 0 else False
                else
                  if n < 153 then
                    if n = 152 then 2∈D.hold 4 else False
                  else
                    if n = 153 then extra D 0 2 1 else False
          else
            if n < 161 then
              if n < 157 then
                if n < 155 then
                  if n = 154 then 2∈D.hold 5 else False
                else
                  if n < 156 then
                    if n = 155 then hit D 0 3 0 else False
                  else
                    if n = 156 then hit D 0 3 1 else False
              else
                if n < 159 then
                  if n < 158 then
                    if n = 157 then hit D 0 3 2 else False
                  else
                    if n = 158 then hit D 0 3 3 else False
                else
                  if n < 160 then
                    if n = 159 then extra D 0 3 0 else False
                  else
                    if n = 160 then 3∈D.hold 4 else False
            else
              if n < 164 then
                if n < 162 then
                  if n = 161 then extra D 0 3 1 else False
                else
                  if n < 163 then
                    if n = 162 then 3∈D.hold 5 else False
                  else
                    if n = 163 then hit D 0 4 0 else False
              else
                if n < 166 then
                  if n < 165 then
                    if n = 164 then hit D 0 4 1 else False
                  else
                    if n = 165 then hit D 0 4 2 else False
                else
                  if n < 167 then
                    if n = 166 then hit D 0 4 3 else False
                  else
                    if n = 167 then extra D 0 4 0 else False
      else
        if n < 196 then
          if n < 182 then
            if n < 175 then
              if n < 171 then
                if n < 169 then
                  if n = 168 then 4∈D.hold 4 else False
                else
                  if n < 170 then
                    if n = 169 then extra D 0 4 1 else False
                  else
                    if n = 170 then 4∈D.hold 5 else False
              else
                if n < 173 then
                  if n < 172 then
                    if n = 171 then hit D 0 5 0 else False
                  else
                    if n = 172 then hit D 0 5 1 else False
                else
                  if n < 174 then
                    if n = 173 then hit D 0 5 2 else False
                  else
                    if n = 174 then hit D 0 5 3 else False
            else
              if n < 178 then
                if n < 176 then
                  if n = 175 then extra D 0 5 0 else False
                else
                  if n < 177 then
                    if n = 176 then 5∈D.hold 4 else False
                  else
                    if n = 177 then extra D 0 5 1 else False
              else
                if n < 180 then
                  if n < 179 then
                    if n = 178 then 5∈D.hold 5 else False
                  else
                    if n = 179 then hit D 0 6 0 else False
                else
                  if n < 181 then
                    if n = 180 then hit D 0 6 1 else False
                  else
                    if n = 181 then hit D 0 6 2 else False
          else
            if n < 189 then
              if n < 185 then
                if n < 183 then
                  if n = 182 then hit D 0 6 3 else False
                else
                  if n < 184 then
                    if n = 183 then extra D 0 6 0 else False
                  else
                    if n = 184 then 6∈D.hold 4 else False
              else
                if n < 187 then
                  if n < 186 then
                    if n = 185 then extra D 0 6 1 else False
                  else
                    if n = 186 then 6∈D.hold 5 else False
                else
                  if n < 188 then
                    if n = 187 then hit D 0 7 0 else False
                  else
                    if n = 188 then hit D 0 7 1 else False
            else
              if n < 192 then
                if n < 190 then
                  if n = 189 then hit D 0 7 2 else False
                else
                  if n < 191 then
                    if n = 190 then hit D 0 7 3 else False
                  else
                    if n = 191 then extra D 0 7 0 else False
              else
                if n < 194 then
                  if n < 193 then
                    if n = 192 then 7∈D.hold 4 else False
                  else
                    if n = 193 then extra D 0 7 1 else False
                else
                  if n < 195 then
                    if n = 194 then 7∈D.hold 5 else False
                  else
                    if n = 195 then hit D 1 0 0 else False
        else
          if n < 210 then
            if n < 203 then
              if n < 199 then
                if n < 197 then
                  if n = 196 then hit D 1 0 1 else False
                else
                  if n < 198 then
                    if n = 197 then hit D 1 0 2 else False
                  else
                    if n = 198 then hit D 1 0 3 else False
              else
                if n < 201 then
                  if n < 200 then
                    if n = 199 then extra D 1 0 0 else False
                  else
                    if n = 200 then extra D 1 0 1 else False
                else
                  if n < 202 then
                    if n = 201 then hit D 1 2 0 else False
                  else
                    if n = 202 then hit D 1 2 1 else False
            else
              if n < 206 then
                if n < 204 then
                  if n = 203 then hit D 1 2 2 else False
                else
                  if n < 205 then
                    if n = 204 then hit D 1 2 3 else False
                  else
                    if n = 205 then extra D 1 2 0 else False
              else
                if n < 208 then
                  if n < 207 then
                    if n = 206 then extra D 1 2 1 else False
                  else
                    if n = 207 then hit D 1 3 0 else False
                else
                  if n < 209 then
                    if n = 208 then hit D 1 3 1 else False
                  else
                    if n = 209 then hit D 1 3 2 else False
          else
            if n < 217 then
              if n < 213 then
                if n < 211 then
                  if n = 210 then hit D 1 3 3 else False
                else
                  if n < 212 then
                    if n = 211 then extra D 1 3 0 else False
                  else
                    if n = 212 then extra D 1 3 1 else False
              else
                if n < 215 then
                  if n < 214 then
                    if n = 213 then hit D 1 4 0 else False
                  else
                    if n = 214 then hit D 1 4 1 else False
                else
                  if n < 216 then
                    if n = 215 then hit D 1 4 2 else False
                  else
                    if n = 216 then hit D 1 4 3 else False
            else
              if n < 220 then
                if n < 218 then
                  if n = 217 then extra D 1 4 0 else False
                else
                  if n < 219 then
                    if n = 218 then extra D 1 4 1 else False
                  else
                    if n = 219 then hit D 1 5 0 else False
              else
                if n < 222 then
                  if n < 221 then
                    if n = 220 then hit D 1 5 1 else False
                  else
                    if n = 221 then hit D 1 5 2 else False
                else
                  if n < 223 then
                    if n = 222 then hit D 1 5 3 else False
                  else
                    if n = 223 then extra D 1 5 0 else False
  else
    if n < 335 then
      if n < 279 then
        if n < 251 then
          if n < 237 then
            if n < 230 then
              if n < 227 then
                if n < 225 then
                  if n = 224 then extra D 1 5 1 else False
                else
                  if n < 226 then
                    if n = 225 then hit D 1 6 0 else False
                  else
                    if n = 226 then hit D 1 6 1 else False
              else
                if n < 228 then
                  if n = 227 then hit D 1 6 2 else False
                else
                  if n < 229 then
                    if n = 228 then hit D 1 6 3 else False
                  else
                    if n = 229 then extra D 1 6 0 else False
            else
              if n < 233 then
                if n < 231 then
                  if n = 230 then extra D 1 6 1 else False
                else
                  if n < 232 then
                    if n = 231 then hit D 1 7 0 else False
                  else
                    if n = 232 then hit D 1 7 1 else False
              else
                if n < 235 then
                  if n < 234 then
                    if n = 233 then hit D 1 7 2 else False
                  else
                    if n = 234 then hit D 1 7 3 else False
                else
                  if n < 236 then
                    if n = 235 then extra D 1 7 0 else False
                  else
                    if n = 236 then extra D 1 7 1 else False
          else
            if n < 244 then
              if n < 240 then
                if n < 238 then
                  if n = 237 then hit D 2 0 0 else False
                else
                  if n < 239 then
                    if n = 238 then hit D 2 0 1 else False
                  else
                    if n = 239 then hit D 2 0 2 else False
              else
                if n < 242 then
                  if n < 241 then
                    if n = 240 then hit D 2 0 3 else False
                  else
                    if n = 241 then extra D 2 0 0 else False
                else
                  if n < 243 then
                    if n = 242 then extra D 2 0 1 else False
                  else
                    if n = 243 then hit D 2 1 0 else False
            else
              if n < 247 then
                if n < 245 then
                  if n = 244 then hit D 2 1 1 else False
                else
                  if n < 246 then
                    if n = 245 then hit D 2 1 2 else False
                  else
                    if n = 246 then hit D 2 1 3 else False
              else
                if n < 249 then
                  if n < 248 then
                    if n = 247 then extra D 2 1 0 else False
                  else
                    if n = 248 then extra D 2 1 1 else False
                else
                  if n < 250 then
                    if n = 249 then hit D 2 3 0 else False
                  else
                    if n = 250 then hit D 2 3 1 else False
        else
          if n < 265 then
            if n < 258 then
              if n < 254 then
                if n < 252 then
                  if n = 251 then hit D 2 3 2 else False
                else
                  if n < 253 then
                    if n = 252 then hit D 2 3 3 else False
                  else
                    if n = 253 then extra D 2 3 0 else False
              else
                if n < 256 then
                  if n < 255 then
                    if n = 254 then extra D 2 3 1 else False
                  else
                    if n = 255 then hit D 2 4 0 else False
                else
                  if n < 257 then
                    if n = 256 then hit D 2 4 1 else False
                  else
                    if n = 257 then hit D 2 4 2 else False
            else
              if n < 261 then
                if n < 259 then
                  if n = 258 then hit D 2 4 3 else False
                else
                  if n < 260 then
                    if n = 259 then extra D 2 4 0 else False
                  else
                    if n = 260 then extra D 2 4 1 else False
              else
                if n < 263 then
                  if n < 262 then
                    if n = 261 then hit D 2 5 0 else False
                  else
                    if n = 262 then hit D 2 5 1 else False
                else
                  if n < 264 then
                    if n = 263 then hit D 2 5 2 else False
                  else
                    if n = 264 then hit D 2 5 3 else False
          else
            if n < 272 then
              if n < 268 then
                if n < 266 then
                  if n = 265 then extra D 2 5 0 else False
                else
                  if n < 267 then
                    if n = 266 then extra D 2 5 1 else False
                  else
                    if n = 267 then hit D 2 6 0 else False
              else
                if n < 270 then
                  if n < 269 then
                    if n = 268 then hit D 2 6 1 else False
                  else
                    if n = 269 then hit D 2 6 2 else False
                else
                  if n < 271 then
                    if n = 270 then hit D 2 6 3 else False
                  else
                    if n = 271 then extra D 2 6 0 else False
            else
              if n < 275 then
                if n < 273 then
                  if n = 272 then extra D 2 6 1 else False
                else
                  if n < 274 then
                    if n = 273 then hit D 2 7 0 else False
                  else
                    if n = 274 then hit D 2 7 1 else False
              else
                if n < 277 then
                  if n < 276 then
                    if n = 275 then hit D 2 7 2 else False
                  else
                    if n = 276 then hit D 2 7 3 else False
                else
                  if n < 278 then
                    if n = 277 then extra D 2 7 0 else False
                  else
                    if n = 278 then extra D 2 7 1 else False
      else
        if n < 307 then
          if n < 293 then
            if n < 286 then
              if n < 282 then
                if n < 280 then
                  if n = 279 then hit D 3 0 0 else False
                else
                  if n < 281 then
                    if n = 280 then hit D 3 0 1 else False
                  else
                    if n = 281 then hit D 3 0 2 else False
              else
                if n < 284 then
                  if n < 283 then
                    if n = 282 then hit D 3 0 3 else False
                  else
                    if n = 283 then extra D 3 0 0 else False
                else
                  if n < 285 then
                    if n = 284 then extra D 3 0 1 else False
                  else
                    if n = 285 then hit D 3 1 0 else False
            else
              if n < 289 then
                if n < 287 then
                  if n = 286 then hit D 3 1 1 else False
                else
                  if n < 288 then
                    if n = 287 then hit D 3 1 2 else False
                  else
                    if n = 288 then hit D 3 1 3 else False
              else
                if n < 291 then
                  if n < 290 then
                    if n = 289 then extra D 3 1 0 else False
                  else
                    if n = 290 then extra D 3 1 1 else False
                else
                  if n < 292 then
                    if n = 291 then hit D 3 2 0 else False
                  else
                    if n = 292 then hit D 3 2 1 else False
          else
            if n < 300 then
              if n < 296 then
                if n < 294 then
                  if n = 293 then hit D 3 2 2 else False
                else
                  if n < 295 then
                    if n = 294 then hit D 3 2 3 else False
                  else
                    if n = 295 then extra D 3 2 0 else False
              else
                if n < 298 then
                  if n < 297 then
                    if n = 296 then extra D 3 2 1 else False
                  else
                    if n = 297 then hit D 3 4 0 else False
                else
                  if n < 299 then
                    if n = 298 then hit D 3 4 1 else False
                  else
                    if n = 299 then hit D 3 4 2 else False
            else
              if n < 303 then
                if n < 301 then
                  if n = 300 then hit D 3 4 3 else False
                else
                  if n < 302 then
                    if n = 301 then extra D 3 4 0 else False
                  else
                    if n = 302 then extra D 3 4 1 else False
              else
                if n < 305 then
                  if n < 304 then
                    if n = 303 then hit D 3 5 0 else False
                  else
                    if n = 304 then hit D 3 5 1 else False
                else
                  if n < 306 then
                    if n = 305 then hit D 3 5 2 else False
                  else
                    if n = 306 then hit D 3 5 3 else False
        else
          if n < 321 then
            if n < 314 then
              if n < 310 then
                if n < 308 then
                  if n = 307 then extra D 3 5 0 else False
                else
                  if n < 309 then
                    if n = 308 then extra D 3 5 1 else False
                  else
                    if n = 309 then hit D 3 6 0 else False
              else
                if n < 312 then
                  if n < 311 then
                    if n = 310 then hit D 3 6 1 else False
                  else
                    if n = 311 then hit D 3 6 2 else False
                else
                  if n < 313 then
                    if n = 312 then hit D 3 6 3 else False
                  else
                    if n = 313 then extra D 3 6 0 else False
            else
              if n < 317 then
                if n < 315 then
                  if n = 314 then extra D 3 6 1 else False
                else
                  if n < 316 then
                    if n = 315 then hit D 3 7 0 else False
                  else
                    if n = 316 then hit D 3 7 1 else False
              else
                if n < 319 then
                  if n < 318 then
                    if n = 317 then hit D 3 7 2 else False
                  else
                    if n = 318 then hit D 3 7 3 else False
                else
                  if n < 320 then
                    if n = 319 then extra D 3 7 0 else False
                  else
                    if n = 320 then extra D 3 7 1 else False
          else
            if n < 328 then
              if n < 324 then
                if n < 322 then
                  if n = 321 then hit D 4 0 0 else False
                else
                  if n < 323 then
                    if n = 322 then hit D 4 0 1 else False
                  else
                    if n = 323 then hit D 4 0 2 else False
              else
                if n < 326 then
                  if n < 325 then
                    if n = 324 then hit D 4 0 3 else False
                  else
                    if n = 325 then extra D 4 0 0 else False
                else
                  if n < 327 then
                    if n = 326 then extra D 4 0 1 else False
                  else
                    if n = 327 then hit D 4 1 0 else False
            else
              if n < 331 then
                if n < 329 then
                  if n = 328 then hit D 4 1 1 else False
                else
                  if n < 330 then
                    if n = 329 then hit D 4 1 2 else False
                  else
                    if n = 330 then hit D 4 1 3 else False
              else
                if n < 333 then
                  if n < 332 then
                    if n = 331 then extra D 4 1 0 else False
                  else
                    if n = 332 then extra D 4 1 1 else False
                else
                  if n < 334 then
                    if n = 333 then hit D 4 2 0 else False
                  else
                    if n = 334 then hit D 4 2 1 else False
    else
      if n < 391 then
        if n < 363 then
          if n < 349 then
            if n < 342 then
              if n < 338 then
                if n < 336 then
                  if n = 335 then hit D 4 2 2 else False
                else
                  if n < 337 then
                    if n = 336 then hit D 4 2 3 else False
                  else
                    if n = 337 then extra D 4 2 0 else False
              else
                if n < 340 then
                  if n < 339 then
                    if n = 338 then extra D 4 2 1 else False
                  else
                    if n = 339 then hit D 4 3 0 else False
                else
                  if n < 341 then
                    if n = 340 then hit D 4 3 1 else False
                  else
                    if n = 341 then hit D 4 3 2 else False
            else
              if n < 345 then
                if n < 343 then
                  if n = 342 then hit D 4 3 3 else False
                else
                  if n < 344 then
                    if n = 343 then extra D 4 3 0 else False
                  else
                    if n = 344 then extra D 4 3 1 else False
              else
                if n < 347 then
                  if n < 346 then
                    if n = 345 then hit D 4 5 0 else False
                  else
                    if n = 346 then hit D 4 5 1 else False
                else
                  if n < 348 then
                    if n = 347 then hit D 4 5 2 else False
                  else
                    if n = 348 then hit D 4 5 3 else False
          else
            if n < 356 then
              if n < 352 then
                if n < 350 then
                  if n = 349 then extra D 4 5 0 else False
                else
                  if n < 351 then
                    if n = 350 then extra D 4 5 1 else False
                  else
                    if n = 351 then hit D 4 6 0 else False
              else
                if n < 354 then
                  if n < 353 then
                    if n = 352 then hit D 4 6 1 else False
                  else
                    if n = 353 then hit D 4 6 2 else False
                else
                  if n < 355 then
                    if n = 354 then hit D 4 6 3 else False
                  else
                    if n = 355 then extra D 4 6 0 else False
            else
              if n < 359 then
                if n < 357 then
                  if n = 356 then extra D 4 6 1 else False
                else
                  if n < 358 then
                    if n = 357 then hit D 4 7 0 else False
                  else
                    if n = 358 then hit D 4 7 1 else False
              else
                if n < 361 then
                  if n < 360 then
                    if n = 359 then hit D 4 7 2 else False
                  else
                    if n = 360 then hit D 4 7 3 else False
                else
                  if n < 362 then
                    if n = 361 then extra D 4 7 0 else False
                  else
                    if n = 362 then extra D 4 7 1 else False
        else
          if n < 377 then
            if n < 370 then
              if n < 366 then
                if n < 364 then
                  if n = 363 then hit D 5 0 0 else False
                else
                  if n < 365 then
                    if n = 364 then hit D 5 0 1 else False
                  else
                    if n = 365 then hit D 5 0 2 else False
              else
                if n < 368 then
                  if n < 367 then
                    if n = 366 then hit D 5 0 3 else False
                  else
                    if n = 367 then extra D 5 0 0 else False
                else
                  if n < 369 then
                    if n = 368 then extra D 5 0 1 else False
                  else
                    if n = 369 then hit D 5 1 0 else False
            else
              if n < 373 then
                if n < 371 then
                  if n = 370 then hit D 5 1 1 else False
                else
                  if n < 372 then
                    if n = 371 then hit D 5 1 2 else False
                  else
                    if n = 372 then hit D 5 1 3 else False
              else
                if n < 375 then
                  if n < 374 then
                    if n = 373 then extra D 5 1 0 else False
                  else
                    if n = 374 then extra D 5 1 1 else False
                else
                  if n < 376 then
                    if n = 375 then hit D 5 2 0 else False
                  else
                    if n = 376 then hit D 5 2 1 else False
          else
            if n < 384 then
              if n < 380 then
                if n < 378 then
                  if n = 377 then hit D 5 2 2 else False
                else
                  if n < 379 then
                    if n = 378 then hit D 5 2 3 else False
                  else
                    if n = 379 then extra D 5 2 0 else False
              else
                if n < 382 then
                  if n < 381 then
                    if n = 380 then extra D 5 2 1 else False
                  else
                    if n = 381 then hit D 5 3 0 else False
                else
                  if n < 383 then
                    if n = 382 then hit D 5 3 1 else False
                  else
                    if n = 383 then hit D 5 3 2 else False
            else
              if n < 387 then
                if n < 385 then
                  if n = 384 then hit D 5 3 3 else False
                else
                  if n < 386 then
                    if n = 385 then extra D 5 3 0 else False
                  else
                    if n = 386 then extra D 5 3 1 else False
              else
                if n < 389 then
                  if n < 388 then
                    if n = 387 then hit D 5 4 0 else False
                  else
                    if n = 388 then hit D 5 4 1 else False
                else
                  if n < 390 then
                    if n = 389 then hit D 5 4 2 else False
                  else
                    if n = 390 then hit D 5 4 3 else False
      else
        if n < 419 then
          if n < 405 then
            if n < 398 then
              if n < 394 then
                if n < 392 then
                  if n = 391 then extra D 5 4 0 else False
                else
                  if n < 393 then
                    if n = 392 then extra D 5 4 1 else False
                  else
                    if n = 393 then hit D 5 6 0 else False
              else
                if n < 396 then
                  if n < 395 then
                    if n = 394 then hit D 5 6 1 else False
                  else
                    if n = 395 then hit D 5 6 2 else False
                else
                  if n < 397 then
                    if n = 396 then hit D 5 6 3 else False
                  else
                    if n = 397 then extra D 5 6 0 else False
            else
              if n < 401 then
                if n < 399 then
                  if n = 398 then extra D 5 6 1 else False
                else
                  if n < 400 then
                    if n = 399 then hit D 5 7 0 else False
                  else
                    if n = 400 then hit D 5 7 1 else False
              else
                if n < 403 then
                  if n < 402 then
                    if n = 401 then hit D 5 7 2 else False
                  else
                    if n = 402 then hit D 5 7 3 else False
                else
                  if n < 404 then
                    if n = 403 then extra D 5 7 0 else False
                  else
                    if n = 404 then extra D 5 7 1 else False
          else
            if n < 412 then
              if n < 408 then
                if n < 406 then
                  if n = 405 then hit D 6 0 0 else False
                else
                  if n < 407 then
                    if n = 406 then hit D 6 0 1 else False
                  else
                    if n = 407 then hit D 6 0 2 else False
              else
                if n < 410 then
                  if n < 409 then
                    if n = 408 then hit D 6 0 3 else False
                  else
                    if n = 409 then extra D 6 0 0 else False
                else
                  if n < 411 then
                    if n = 410 then extra D 6 0 1 else False
                  else
                    if n = 411 then hit D 6 1 0 else False
            else
              if n < 415 then
                if n < 413 then
                  if n = 412 then hit D 6 1 1 else False
                else
                  if n < 414 then
                    if n = 413 then hit D 6 1 2 else False
                  else
                    if n = 414 then hit D 6 1 3 else False
              else
                if n < 417 then
                  if n < 416 then
                    if n = 415 then extra D 6 1 0 else False
                  else
                    if n = 416 then extra D 6 1 1 else False
                else
                  if n < 418 then
                    if n = 417 then hit D 6 2 0 else False
                  else
                    if n = 418 then hit D 6 2 1 else False
        else
          if n < 433 then
            if n < 426 then
              if n < 422 then
                if n < 420 then
                  if n = 419 then hit D 6 2 2 else False
                else
                  if n < 421 then
                    if n = 420 then hit D 6 2 3 else False
                  else
                    if n = 421 then extra D 6 2 0 else False
              else
                if n < 424 then
                  if n < 423 then
                    if n = 422 then extra D 6 2 1 else False
                  else
                    if n = 423 then hit D 6 3 0 else False
                else
                  if n < 425 then
                    if n = 424 then hit D 6 3 1 else False
                  else
                    if n = 425 then hit D 6 3 2 else False
            else
              if n < 429 then
                if n < 427 then
                  if n = 426 then hit D 6 3 3 else False
                else
                  if n < 428 then
                    if n = 427 then extra D 6 3 0 else False
                  else
                    if n = 428 then extra D 6 3 1 else False
              else
                if n < 431 then
                  if n < 430 then
                    if n = 429 then hit D 6 4 0 else False
                  else
                    if n = 430 then hit D 6 4 1 else False
                else
                  if n < 432 then
                    if n = 431 then hit D 6 4 2 else False
                  else
                    if n = 432 then hit D 6 4 3 else False
          else
            if n < 440 then
              if n < 436 then
                if n < 434 then
                  if n = 433 then extra D 6 4 0 else False
                else
                  if n < 435 then
                    if n = 434 then extra D 6 4 1 else False
                  else
                    if n = 435 then hit D 6 5 0 else False
              else
                if n < 438 then
                  if n < 437 then
                    if n = 436 then hit D 6 5 1 else False
                  else
                    if n = 437 then hit D 6 5 2 else False
                else
                  if n < 439 then
                    if n = 438 then hit D 6 5 3 else False
                  else
                    if n = 439 then extra D 6 5 0 else False
            else
              if n < 443 then
                if n < 441 then
                  if n = 440 then extra D 6 5 1 else False
                else
                  if n < 442 then
                    if n = 441 then hit D 6 7 0 else False
                  else
                    if n = 442 then hit D 6 7 1 else False
              else
                if n < 445 then
                  if n < 444 then
                    if n = 443 then hit D 6 7 2 else False
                  else
                    if n = 444 then hit D 6 7 3 else False
                else
                  if n < 446 then
                    if n = 445 then extra D 6 7 0 else False
                  else
                    if n = 446 then extra D 6 7 1 else False
theorem cutPPPPPPP {P0 P1 P2 P3 P4 P5 P6 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6)) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNN {P0 P1 P2 : Prop} (bad : P0 → P1 → P2 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr z)))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

end Cached8101.ER711Trace
