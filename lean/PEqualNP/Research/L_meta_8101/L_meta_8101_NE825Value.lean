import PEqualNP.Research.L_meta_8101.L_meta_8101_P6DoubleDiagram
import PEqualNP.Research.L_meta_8101.L_meta_8101_NE825TraceInput
namespace Cached8101.NE825Trace
open NineDouble
set_option maxRecDepth 8000
set_option linter.unusedVariables false
def value (D : Diagram) (n : Nat) : Prop :=
  if n < 265 then
    if n < 133 then
      if n < 67 then
        if n < 34 then
          if n < 17 then
            if n < 9 then
              if n < 5 then
                if n < 3 then
                  if n < 2 then
                    if n = 1 then 0∈D.adj 0 else False
                  else
                    if n = 2 then 1∈D.adj 0 else False
                else
                  if n < 4 then
                    if n = 3 then 2∈D.adj 0 else False
                  else
                    if n = 4 then 3∈D.adj 0 else False
              else
                if n < 7 then
                  if n < 6 then
                    if n = 5 then 4∈D.adj 0 else False
                  else
                    if n = 6 then 5∈D.adj 0 else False
                else
                  if n < 8 then
                    if n = 7 then 6∈D.adj 0 else False
                  else
                    if n = 8 then 7∈D.adj 0 else False
            else
              if n < 13 then
                if n < 11 then
                  if n < 10 then
                    if n = 9 then 0∈D.adj 1 else False
                  else
                    if n = 10 then 1∈D.adj 1 else False
                else
                  if n < 12 then
                    if n = 11 then 2∈D.adj 1 else False
                  else
                    if n = 12 then 3∈D.adj 1 else False
              else
                if n < 15 then
                  if n < 14 then
                    if n = 13 then 4∈D.adj 1 else False
                  else
                    if n = 14 then 5∈D.adj 1 else False
                else
                  if n < 16 then
                    if n = 15 then 6∈D.adj 1 else False
                  else
                    if n = 16 then 7∈D.adj 1 else False
          else
            if n < 25 then
              if n < 21 then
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
                if n < 23 then
                  if n < 22 then
                    if n = 21 then 4∈D.adj 2 else False
                  else
                    if n = 22 then 5∈D.adj 2 else False
                else
                  if n < 24 then
                    if n = 23 then 6∈D.adj 2 else False
                  else
                    if n = 24 then 7∈D.adj 2 else False
            else
              if n < 29 then
                if n < 27 then
                  if n < 26 then
                    if n = 25 then 0∈D.adj 3 else False
                  else
                    if n = 26 then 1∈D.adj 3 else False
                else
                  if n < 28 then
                    if n = 27 then 2∈D.adj 3 else False
                  else
                    if n = 28 then 3∈D.adj 3 else False
              else
                if n < 31 then
                  if n < 30 then
                    if n = 29 then 4∈D.adj 3 else False
                  else
                    if n = 30 then 5∈D.adj 3 else False
                else
                  if n < 32 then
                    if n = 31 then 6∈D.adj 3 else False
                  else
                    if n < 33 then
                      if n = 32 then 7∈D.adj 3 else False
                    else
                      if n = 33 then 0∈D.adj 4 else False
        else
          if n < 50 then
            if n < 42 then
              if n < 38 then
                if n < 36 then
                  if n < 35 then
                    if n = 34 then 1∈D.adj 4 else False
                  else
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
              if n < 46 then
                if n < 44 then
                  if n < 43 then
                    if n = 42 then 1∈D.adj 5 else False
                  else
                    if n = 43 then 2∈D.adj 5 else False
                else
                  if n < 45 then
                    if n = 44 then 3∈D.adj 5 else False
                  else
                    if n = 45 then 4∈D.adj 5 else False
              else
                if n < 48 then
                  if n < 47 then
                    if n = 46 then 5∈D.adj 5 else False
                  else
                    if n = 47 then 6∈D.adj 5 else False
                else
                  if n < 49 then
                    if n = 48 then 7∈D.adj 5 else False
                  else
                    if n = 49 then 0∈D.adj 6 else False
          else
            if n < 58 then
              if n < 54 then
                if n < 52 then
                  if n < 51 then
                    if n = 50 then 1∈D.adj 6 else False
                  else
                    if n = 51 then 2∈D.adj 6 else False
                else
                  if n < 53 then
                    if n = 52 then 3∈D.adj 6 else False
                  else
                    if n = 53 then 4∈D.adj 6 else False
              else
                if n < 56 then
                  if n < 55 then
                    if n = 54 then 5∈D.adj 6 else False
                  else
                    if n = 55 then 6∈D.adj 6 else False
                else
                  if n < 57 then
                    if n = 56 then 7∈D.adj 6 else False
                  else
                    if n = 57 then 0∈D.adj 7 else False
            else
              if n < 62 then
                if n < 60 then
                  if n < 59 then
                    if n = 58 then 1∈D.adj 7 else False
                  else
                    if n = 59 then 2∈D.adj 7 else False
                else
                  if n < 61 then
                    if n = 60 then 3∈D.adj 7 else False
                  else
                    if n = 61 then 4∈D.adj 7 else False
              else
                if n < 64 then
                  if n < 63 then
                    if n = 62 then 5∈D.adj 7 else False
                  else
                    if n = 63 then 6∈D.adj 7 else False
                else
                  if n < 65 then
                    if n = 64 then 7∈D.adj 7 else False
                  else
                    if n < 66 then
                      if n = 65 then 0∈D.adj 8 else False
                    else
                      if n = 66 then 1∈D.adj 8 else False
      else
        if n < 100 then
          if n < 83 then
            if n < 75 then
              if n < 71 then
                if n < 69 then
                  if n < 68 then
                    if n = 67 then 2∈D.adj 8 else False
                  else
                    if n = 68 then 3∈D.adj 8 else False
                else
                  if n < 70 then
                    if n = 69 then 4∈D.adj 8 else False
                  else
                    if n = 70 then 5∈D.adj 8 else False
              else
                if n < 73 then
                  if n < 72 then
                    if n = 71 then 6∈D.adj 8 else False
                  else
                    if n = 72 then 7∈D.adj 8 else False
                else
                  if n < 74 then
                    if n = 73 then 0∈D.miss 3 else False
                  else
                    if n = 74 then 1∈D.miss 3 else False
            else
              if n < 79 then
                if n < 77 then
                  if n < 76 then
                    if n = 75 then 2∈D.miss 3 else False
                  else
                    if n = 76 then 3∈D.miss 3 else False
                else
                  if n < 78 then
                    if n = 77 then 4∈D.miss 3 else False
                  else
                    if n = 78 then 5∈D.miss 3 else False
              else
                if n < 81 then
                  if n < 80 then
                    if n = 79 then 6∈D.miss 3 else False
                  else
                    if n = 80 then 7∈D.miss 3 else False
                else
                  if n < 82 then
                    if n = 81 then 0∈D.miss 4 else False
                  else
                    if n = 82 then 1∈D.miss 4 else False
          else
            if n < 91 then
              if n < 87 then
                if n < 85 then
                  if n < 84 then
                    if n = 83 then 2∈D.miss 4 else False
                  else
                    if n = 84 then 3∈D.miss 4 else False
                else
                  if n < 86 then
                    if n = 85 then 4∈D.miss 4 else False
                  else
                    if n = 86 then 5∈D.miss 4 else False
              else
                if n < 89 then
                  if n < 88 then
                    if n = 87 then 6∈D.miss 4 else False
                  else
                    if n = 88 then 7∈D.miss 4 else False
                else
                  if n < 90 then
                    if n = 89 then 0∈D.miss 5 else False
                  else
                    if n = 90 then 1∈D.miss 5 else False
            else
              if n < 95 then
                if n < 93 then
                  if n < 92 then
                    if n = 91 then 2∈D.miss 5 else False
                  else
                    if n = 92 then 3∈D.miss 5 else False
                else
                  if n < 94 then
                    if n = 93 then 4∈D.miss 5 else False
                  else
                    if n = 94 then 5∈D.miss 5 else False
              else
                if n < 97 then
                  if n < 96 then
                    if n = 95 then 6∈D.miss 5 else False
                  else
                    if n = 96 then 7∈D.miss 5 else False
                else
                  if n < 98 then
                    if n = 97 then 0∈D.hold 0 else False
                  else
                    if n < 99 then
                      if n = 98 then 0∈D.hold 1 else False
                    else
                      if n = 99 then 1∈D.hold 0 else False
        else
          if n < 116 then
            if n < 108 then
              if n < 104 then
                if n < 102 then
                  if n < 101 then
                    if n = 100 then 1∈D.hold 1 else False
                  else
                    if n = 101 then 2∈D.hold 0 else False
                else
                  if n < 103 then
                    if n = 102 then 2∈D.hold 1 else False
                  else
                    if n = 103 then 3∈D.hold 0 else False
              else
                if n < 106 then
                  if n < 105 then
                    if n = 104 then 3∈D.hold 1 else False
                  else
                    if n = 105 then 4∈D.hold 0 else False
                else
                  if n < 107 then
                    if n = 106 then 4∈D.hold 1 else False
                  else
                    if n = 107 then 5∈D.hold 0 else False
            else
              if n < 112 then
                if n < 110 then
                  if n < 109 then
                    if n = 108 then 5∈D.hold 1 else False
                  else
                    if n = 109 then 6∈D.hold 0 else False
                else
                  if n < 111 then
                    if n = 110 then 6∈D.hold 1 else False
                  else
                    if n = 111 then 7∈D.hold 0 else False
              else
                if n < 114 then
                  if n < 113 then
                    if n = 112 then 7∈D.hold 1 else False
                  else
                    if n = 113 then 0∈D.hold 2 else False
                else
                  if n < 115 then
                    if n = 114 then 1∈D.hold 2 else False
                  else
                    if n = 115 then 2∈D.hold 2 else False
          else
            if n < 124 then
              if n < 120 then
                if n < 118 then
                  if n < 117 then
                    if n = 116 then 3∈D.hold 2 else False
                  else
                    if n = 117 then 4∈D.hold 2 else False
                else
                  if n < 119 then
                    if n = 118 then 5∈D.hold 2 else False
                  else
                    if n = 119 then 6∈D.hold 2 else False
              else
                if n < 122 then
                  if n < 121 then
                    if n = 120 then 7∈D.hold 2 else False
                  else
                    if n = 121 then 0∈D.hold 3 else False
                else
                  if n < 123 then
                    if n = 122 then 0∈D.hold 4 else False
                  else
                    if n = 123 then 0∈D.hold 5 else False
            else
              if n < 128 then
                if n < 126 then
                  if n < 125 then
                    if n = 124 then NineDouble.route D 0 0 else False
                  else
                    if n = 125 then NineDouble.route D 0 1 else False
                else
                  if n < 127 then
                    if n = 126 then NineDouble.route D 0 2 else False
                  else
                    if n = 127 then NineDouble.route D 0 3 else False
              else
                if n < 130 then
                  if n < 129 then
                    if n = 128 then 1∈D.hold 3 else False
                  else
                    if n = 129 then 2∈D.hold 3 else False
                else
                  if n < 131 then
                    if n = 130 then 3∈D.hold 3 else False
                  else
                    if n < 132 then
                      if n = 131 then 4∈D.hold 3 else False
                    else
                      if n = 132 then 5∈D.hold 3 else False
    else
      if n < 199 then
        if n < 166 then
          if n < 149 then
            if n < 141 then
              if n < 137 then
                if n < 135 then
                  if n < 134 then
                    if n = 133 then 6∈D.hold 3 else False
                  else
                    if n = 134 then 7∈D.hold 3 else False
                else
                  if n < 136 then
                    if n = 135 then NineDouble.route D 0 4 else False
                  else
                    if n = 136 then 1∈D.hold 4 else False
              else
                if n < 139 then
                  if n < 138 then
                    if n = 137 then 2∈D.hold 4 else False
                  else
                    if n = 138 then 3∈D.hold 4 else False
                else
                  if n < 140 then
                    if n = 139 then 4∈D.hold 4 else False
                  else
                    if n = 140 then 5∈D.hold 4 else False
            else
              if n < 145 then
                if n < 143 then
                  if n < 142 then
                    if n = 141 then 6∈D.hold 4 else False
                  else
                    if n = 142 then 7∈D.hold 4 else False
                else
                  if n < 144 then
                    if n = 143 then NineDouble.route D 0 5 else False
                  else
                    if n = 144 then 1∈D.hold 5 else False
              else
                if n < 147 then
                  if n < 146 then
                    if n = 145 then 2∈D.hold 5 else False
                  else
                    if n = 146 then 3∈D.hold 5 else False
                else
                  if n < 148 then
                    if n = 147 then 4∈D.hold 5 else False
                  else
                    if n = 148 then 5∈D.hold 5 else False
          else
            if n < 157 then
              if n < 153 then
                if n < 151 then
                  if n < 150 then
                    if n = 149 then 6∈D.hold 5 else False
                  else
                    if n = 150 then 7∈D.hold 5 else False
                else
                  if n < 152 then
                    if n = 151 then NineDouble.hit D 0 1 0 else False
                  else
                    if n = 152 then NineDouble.hit D 0 1 1 else False
              else
                if n < 155 then
                  if n < 154 then
                    if n = 153 then NineDouble.hit D 0 1 2 else False
                  else
                    if n = 154 then NineDouble.hit D 0 1 3 else False
                else
                  if n < 156 then
                    if n = 155 then NineDouble.hit D 0 1 4 else False
                  else
                    if n = 156 then NineDouble.hit D 0 1 5 else False
            else
              if n < 161 then
                if n < 159 then
                  if n < 158 then
                    if n = 157 then NineDouble.hit D 0 2 0 else False
                  else
                    if n = 158 then NineDouble.hit D 0 2 1 else False
                else
                  if n < 160 then
                    if n = 159 then NineDouble.hit D 0 2 2 else False
                  else
                    if n = 160 then NineDouble.hit D 0 2 3 else False
              else
                if n < 163 then
                  if n < 162 then
                    if n = 161 then NineDouble.hit D 0 2 4 else False
                  else
                    if n = 162 then NineDouble.hit D 0 2 5 else False
                else
                  if n < 164 then
                    if n = 163 then NineDouble.hit D 0 3 0 else False
                  else
                    if n < 165 then
                      if n = 164 then NineDouble.hit D 0 3 1 else False
                    else
                      if n = 165 then NineDouble.hit D 0 3 2 else False
        else
          if n < 182 then
            if n < 174 then
              if n < 170 then
                if n < 168 then
                  if n < 167 then
                    if n = 166 then NineDouble.hit D 0 3 3 else False
                  else
                    if n = 167 then NineDouble.hit D 0 3 4 else False
                else
                  if n < 169 then
                    if n = 168 then NineDouble.hit D 0 3 5 else False
                  else
                    if n = 169 then NineDouble.hit D 0 4 0 else False
              else
                if n < 172 then
                  if n < 171 then
                    if n = 170 then NineDouble.hit D 0 4 1 else False
                  else
                    if n = 171 then NineDouble.hit D 0 4 2 else False
                else
                  if n < 173 then
                    if n = 172 then NineDouble.hit D 0 4 3 else False
                  else
                    if n = 173 then NineDouble.hit D 0 4 4 else False
            else
              if n < 178 then
                if n < 176 then
                  if n < 175 then
                    if n = 174 then NineDouble.hit D 0 4 5 else False
                  else
                    if n = 175 then NineDouble.hit D 0 5 0 else False
                else
                  if n < 177 then
                    if n = 176 then NineDouble.hit D 0 5 1 else False
                  else
                    if n = 177 then NineDouble.hit D 0 5 2 else False
              else
                if n < 180 then
                  if n < 179 then
                    if n = 178 then NineDouble.hit D 0 5 3 else False
                  else
                    if n = 179 then NineDouble.hit D 0 5 4 else False
                else
                  if n < 181 then
                    if n = 180 then NineDouble.hit D 0 5 5 else False
                  else
                    if n = 181 then NineDouble.hit D 0 6 0 else False
          else
            if n < 190 then
              if n < 186 then
                if n < 184 then
                  if n < 183 then
                    if n = 182 then NineDouble.hit D 0 6 1 else False
                  else
                    if n = 183 then NineDouble.hit D 0 6 2 else False
                else
                  if n < 185 then
                    if n = 184 then NineDouble.hit D 0 6 3 else False
                  else
                    if n = 185 then NineDouble.hit D 0 6 4 else False
              else
                if n < 188 then
                  if n < 187 then
                    if n = 186 then NineDouble.hit D 0 6 5 else False
                  else
                    if n = 187 then NineDouble.hit D 0 7 0 else False
                else
                  if n < 189 then
                    if n = 188 then NineDouble.hit D 0 7 1 else False
                  else
                    if n = 189 then NineDouble.hit D 0 7 2 else False
            else
              if n < 194 then
                if n < 192 then
                  if n < 191 then
                    if n = 190 then NineDouble.hit D 0 7 3 else False
                  else
                    if n = 191 then NineDouble.hit D 0 7 4 else False
                else
                  if n < 193 then
                    if n = 192 then NineDouble.hit D 0 7 5 else False
                  else
                    if n = 193 then NineDouble.route D 1 0 else False
              else
                if n < 196 then
                  if n < 195 then
                    if n = 194 then NineDouble.route D 1 1 else False
                  else
                    if n = 195 then NineDouble.route D 1 2 else False
                else
                  if n < 197 then
                    if n = 196 then NineDouble.route D 1 3 else False
                  else
                    if n < 198 then
                      if n = 197 then NineDouble.route D 1 4 else False
                    else
                      if n = 198 then NineDouble.route D 1 5 else False
      else
        if n < 232 then
          if n < 215 then
            if n < 207 then
              if n < 203 then
                if n < 201 then
                  if n < 200 then
                    if n = 199 then NineDouble.hit D 1 0 0 else False
                  else
                    if n = 200 then NineDouble.hit D 1 0 1 else False
                else
                  if n < 202 then
                    if n = 201 then NineDouble.hit D 1 0 2 else False
                  else
                    if n = 202 then NineDouble.hit D 1 0 3 else False
              else
                if n < 205 then
                  if n < 204 then
                    if n = 203 then NineDouble.hit D 1 0 4 else False
                  else
                    if n = 204 then NineDouble.hit D 1 0 5 else False
                else
                  if n < 206 then
                    if n = 205 then NineDouble.hit D 1 2 0 else False
                  else
                    if n = 206 then NineDouble.hit D 1 2 1 else False
            else
              if n < 211 then
                if n < 209 then
                  if n < 208 then
                    if n = 207 then NineDouble.hit D 1 2 2 else False
                  else
                    if n = 208 then NineDouble.hit D 1 2 3 else False
                else
                  if n < 210 then
                    if n = 209 then NineDouble.hit D 1 2 4 else False
                  else
                    if n = 210 then NineDouble.hit D 1 2 5 else False
              else
                if n < 213 then
                  if n < 212 then
                    if n = 211 then NineDouble.hit D 1 3 0 else False
                  else
                    if n = 212 then NineDouble.hit D 1 3 1 else False
                else
                  if n < 214 then
                    if n = 213 then NineDouble.hit D 1 3 2 else False
                  else
                    if n = 214 then NineDouble.hit D 1 3 3 else False
          else
            if n < 223 then
              if n < 219 then
                if n < 217 then
                  if n < 216 then
                    if n = 215 then NineDouble.hit D 1 3 4 else False
                  else
                    if n = 216 then NineDouble.hit D 1 3 5 else False
                else
                  if n < 218 then
                    if n = 217 then NineDouble.hit D 1 4 0 else False
                  else
                    if n = 218 then NineDouble.hit D 1 4 1 else False
              else
                if n < 221 then
                  if n < 220 then
                    if n = 219 then NineDouble.hit D 1 4 2 else False
                  else
                    if n = 220 then NineDouble.hit D 1 4 3 else False
                else
                  if n < 222 then
                    if n = 221 then NineDouble.hit D 1 4 4 else False
                  else
                    if n = 222 then NineDouble.hit D 1 4 5 else False
            else
              if n < 227 then
                if n < 225 then
                  if n < 224 then
                    if n = 223 then NineDouble.hit D 1 5 0 else False
                  else
                    if n = 224 then NineDouble.hit D 1 5 1 else False
                else
                  if n < 226 then
                    if n = 225 then NineDouble.hit D 1 5 2 else False
                  else
                    if n = 226 then NineDouble.hit D 1 5 3 else False
              else
                if n < 229 then
                  if n < 228 then
                    if n = 227 then NineDouble.hit D 1 5 4 else False
                  else
                    if n = 228 then NineDouble.hit D 1 5 5 else False
                else
                  if n < 230 then
                    if n = 229 then NineDouble.hit D 1 6 0 else False
                  else
                    if n < 231 then
                      if n = 230 then NineDouble.hit D 1 6 1 else False
                    else
                      if n = 231 then NineDouble.hit D 1 6 2 else False
        else
          if n < 248 then
            if n < 240 then
              if n < 236 then
                if n < 234 then
                  if n < 233 then
                    if n = 232 then NineDouble.hit D 1 6 3 else False
                  else
                    if n = 233 then NineDouble.hit D 1 6 4 else False
                else
                  if n < 235 then
                    if n = 234 then NineDouble.hit D 1 6 5 else False
                  else
                    if n = 235 then NineDouble.hit D 1 7 0 else False
              else
                if n < 238 then
                  if n < 237 then
                    if n = 236 then NineDouble.hit D 1 7 1 else False
                  else
                    if n = 237 then NineDouble.hit D 1 7 2 else False
                else
                  if n < 239 then
                    if n = 238 then NineDouble.hit D 1 7 3 else False
                  else
                    if n = 239 then NineDouble.hit D 1 7 4 else False
            else
              if n < 244 then
                if n < 242 then
                  if n < 241 then
                    if n = 240 then NineDouble.hit D 1 7 5 else False
                  else
                    if n = 241 then NineDouble.route D 2 0 else False
                else
                  if n < 243 then
                    if n = 242 then NineDouble.route D 2 1 else False
                  else
                    if n = 243 then NineDouble.route D 2 2 else False
              else
                if n < 246 then
                  if n < 245 then
                    if n = 244 then NineDouble.route D 2 3 else False
                  else
                    if n = 245 then NineDouble.route D 2 4 else False
                else
                  if n < 247 then
                    if n = 246 then NineDouble.route D 2 5 else False
                  else
                    if n = 247 then NineDouble.hit D 2 0 0 else False
          else
            if n < 256 then
              if n < 252 then
                if n < 250 then
                  if n < 249 then
                    if n = 248 then NineDouble.hit D 2 0 1 else False
                  else
                    if n = 249 then NineDouble.hit D 2 0 2 else False
                else
                  if n < 251 then
                    if n = 250 then NineDouble.hit D 2 0 3 else False
                  else
                    if n = 251 then NineDouble.hit D 2 0 4 else False
              else
                if n < 254 then
                  if n < 253 then
                    if n = 252 then NineDouble.hit D 2 0 5 else False
                  else
                    if n = 253 then NineDouble.hit D 2 1 0 else False
                else
                  if n < 255 then
                    if n = 254 then NineDouble.hit D 2 1 1 else False
                  else
                    if n = 255 then NineDouble.hit D 2 1 2 else False
            else
              if n < 260 then
                if n < 258 then
                  if n < 257 then
                    if n = 256 then NineDouble.hit D 2 1 3 else False
                  else
                    if n = 257 then NineDouble.hit D 2 1 4 else False
                else
                  if n < 259 then
                    if n = 258 then NineDouble.hit D 2 1 5 else False
                  else
                    if n = 259 then NineDouble.hit D 2 3 0 else False
              else
                if n < 262 then
                  if n < 261 then
                    if n = 260 then NineDouble.hit D 2 3 1 else False
                  else
                    if n = 261 then NineDouble.hit D 2 3 2 else False
                else
                  if n < 263 then
                    if n = 262 then NineDouble.hit D 2 3 3 else False
                  else
                    if n < 264 then
                      if n = 263 then NineDouble.hit D 2 3 4 else False
                    else
                      if n = 264 then NineDouble.hit D 2 3 5 else False
  else
    if n < 397 then
      if n < 331 then
        if n < 298 then
          if n < 281 then
            if n < 273 then
              if n < 269 then
                if n < 267 then
                  if n < 266 then
                    if n = 265 then NineDouble.hit D 2 4 0 else False
                  else
                    if n = 266 then NineDouble.hit D 2 4 1 else False
                else
                  if n < 268 then
                    if n = 267 then NineDouble.hit D 2 4 2 else False
                  else
                    if n = 268 then NineDouble.hit D 2 4 3 else False
              else
                if n < 271 then
                  if n < 270 then
                    if n = 269 then NineDouble.hit D 2 4 4 else False
                  else
                    if n = 270 then NineDouble.hit D 2 4 5 else False
                else
                  if n < 272 then
                    if n = 271 then NineDouble.hit D 2 5 0 else False
                  else
                    if n = 272 then NineDouble.hit D 2 5 1 else False
            else
              if n < 277 then
                if n < 275 then
                  if n < 274 then
                    if n = 273 then NineDouble.hit D 2 5 2 else False
                  else
                    if n = 274 then NineDouble.hit D 2 5 3 else False
                else
                  if n < 276 then
                    if n = 275 then NineDouble.hit D 2 5 4 else False
                  else
                    if n = 276 then NineDouble.hit D 2 5 5 else False
              else
                if n < 279 then
                  if n < 278 then
                    if n = 277 then NineDouble.hit D 2 6 0 else False
                  else
                    if n = 278 then NineDouble.hit D 2 6 1 else False
                else
                  if n < 280 then
                    if n = 279 then NineDouble.hit D 2 6 2 else False
                  else
                    if n = 280 then NineDouble.hit D 2 6 3 else False
          else
            if n < 289 then
              if n < 285 then
                if n < 283 then
                  if n < 282 then
                    if n = 281 then NineDouble.hit D 2 6 4 else False
                  else
                    if n = 282 then NineDouble.hit D 2 6 5 else False
                else
                  if n < 284 then
                    if n = 283 then NineDouble.hit D 2 7 0 else False
                  else
                    if n = 284 then NineDouble.hit D 2 7 1 else False
              else
                if n < 287 then
                  if n < 286 then
                    if n = 285 then NineDouble.hit D 2 7 2 else False
                  else
                    if n = 286 then NineDouble.hit D 2 7 3 else False
                else
                  if n < 288 then
                    if n = 287 then NineDouble.hit D 2 7 4 else False
                  else
                    if n = 288 then NineDouble.hit D 2 7 5 else False
            else
              if n < 293 then
                if n < 291 then
                  if n < 290 then
                    if n = 289 then NineDouble.route D 3 0 else False
                  else
                    if n = 290 then NineDouble.route D 3 1 else False
                else
                  if n < 292 then
                    if n = 291 then NineDouble.route D 3 2 else False
                  else
                    if n = 292 then NineDouble.route D 3 3 else False
              else
                if n < 295 then
                  if n < 294 then
                    if n = 293 then NineDouble.route D 3 4 else False
                  else
                    if n = 294 then NineDouble.route D 3 5 else False
                else
                  if n < 296 then
                    if n = 295 then NineDouble.hit D 3 0 0 else False
                  else
                    if n < 297 then
                      if n = 296 then NineDouble.hit D 3 0 1 else False
                    else
                      if n = 297 then NineDouble.hit D 3 0 2 else False
        else
          if n < 314 then
            if n < 306 then
              if n < 302 then
                if n < 300 then
                  if n < 299 then
                    if n = 298 then NineDouble.hit D 3 0 3 else False
                  else
                    if n = 299 then NineDouble.hit D 3 0 4 else False
                else
                  if n < 301 then
                    if n = 300 then NineDouble.hit D 3 0 5 else False
                  else
                    if n = 301 then NineDouble.hit D 3 1 0 else False
              else
                if n < 304 then
                  if n < 303 then
                    if n = 302 then NineDouble.hit D 3 1 1 else False
                  else
                    if n = 303 then NineDouble.hit D 3 1 2 else False
                else
                  if n < 305 then
                    if n = 304 then NineDouble.hit D 3 1 3 else False
                  else
                    if n = 305 then NineDouble.hit D 3 1 4 else False
            else
              if n < 310 then
                if n < 308 then
                  if n < 307 then
                    if n = 306 then NineDouble.hit D 3 1 5 else False
                  else
                    if n = 307 then NineDouble.hit D 3 2 0 else False
                else
                  if n < 309 then
                    if n = 308 then NineDouble.hit D 3 2 1 else False
                  else
                    if n = 309 then NineDouble.hit D 3 2 2 else False
              else
                if n < 312 then
                  if n < 311 then
                    if n = 310 then NineDouble.hit D 3 2 3 else False
                  else
                    if n = 311 then NineDouble.hit D 3 2 4 else False
                else
                  if n < 313 then
                    if n = 312 then NineDouble.hit D 3 2 5 else False
                  else
                    if n = 313 then NineDouble.hit D 3 4 0 else False
          else
            if n < 322 then
              if n < 318 then
                if n < 316 then
                  if n < 315 then
                    if n = 314 then NineDouble.hit D 3 4 1 else False
                  else
                    if n = 315 then NineDouble.hit D 3 4 2 else False
                else
                  if n < 317 then
                    if n = 316 then NineDouble.hit D 3 4 3 else False
                  else
                    if n = 317 then NineDouble.hit D 3 4 4 else False
              else
                if n < 320 then
                  if n < 319 then
                    if n = 318 then NineDouble.hit D 3 4 5 else False
                  else
                    if n = 319 then NineDouble.hit D 3 5 0 else False
                else
                  if n < 321 then
                    if n = 320 then NineDouble.hit D 3 5 1 else False
                  else
                    if n = 321 then NineDouble.hit D 3 5 2 else False
            else
              if n < 326 then
                if n < 324 then
                  if n < 323 then
                    if n = 322 then NineDouble.hit D 3 5 3 else False
                  else
                    if n = 323 then NineDouble.hit D 3 5 4 else False
                else
                  if n < 325 then
                    if n = 324 then NineDouble.hit D 3 5 5 else False
                  else
                    if n = 325 then NineDouble.hit D 3 6 0 else False
              else
                if n < 328 then
                  if n < 327 then
                    if n = 326 then NineDouble.hit D 3 6 1 else False
                  else
                    if n = 327 then NineDouble.hit D 3 6 2 else False
                else
                  if n < 329 then
                    if n = 328 then NineDouble.hit D 3 6 3 else False
                  else
                    if n < 330 then
                      if n = 329 then NineDouble.hit D 3 6 4 else False
                    else
                      if n = 330 then NineDouble.hit D 3 6 5 else False
      else
        if n < 364 then
          if n < 347 then
            if n < 339 then
              if n < 335 then
                if n < 333 then
                  if n < 332 then
                    if n = 331 then NineDouble.hit D 3 7 0 else False
                  else
                    if n = 332 then NineDouble.hit D 3 7 1 else False
                else
                  if n < 334 then
                    if n = 333 then NineDouble.hit D 3 7 2 else False
                  else
                    if n = 334 then NineDouble.hit D 3 7 3 else False
              else
                if n < 337 then
                  if n < 336 then
                    if n = 335 then NineDouble.hit D 3 7 4 else False
                  else
                    if n = 336 then NineDouble.hit D 3 7 5 else False
                else
                  if n < 338 then
                    if n = 337 then NineDouble.route D 4 0 else False
                  else
                    if n = 338 then NineDouble.route D 4 1 else False
            else
              if n < 343 then
                if n < 341 then
                  if n < 340 then
                    if n = 339 then NineDouble.route D 4 2 else False
                  else
                    if n = 340 then NineDouble.route D 4 3 else False
                else
                  if n < 342 then
                    if n = 341 then NineDouble.route D 4 4 else False
                  else
                    if n = 342 then NineDouble.route D 4 5 else False
              else
                if n < 345 then
                  if n < 344 then
                    if n = 343 then NineDouble.hit D 4 0 0 else False
                  else
                    if n = 344 then NineDouble.hit D 4 0 1 else False
                else
                  if n < 346 then
                    if n = 345 then NineDouble.hit D 4 0 2 else False
                  else
                    if n = 346 then NineDouble.hit D 4 0 3 else False
          else
            if n < 355 then
              if n < 351 then
                if n < 349 then
                  if n < 348 then
                    if n = 347 then NineDouble.hit D 4 0 4 else False
                  else
                    if n = 348 then NineDouble.hit D 4 0 5 else False
                else
                  if n < 350 then
                    if n = 349 then NineDouble.hit D 4 1 0 else False
                  else
                    if n = 350 then NineDouble.hit D 4 1 1 else False
              else
                if n < 353 then
                  if n < 352 then
                    if n = 351 then NineDouble.hit D 4 1 2 else False
                  else
                    if n = 352 then NineDouble.hit D 4 1 3 else False
                else
                  if n < 354 then
                    if n = 353 then NineDouble.hit D 4 1 4 else False
                  else
                    if n = 354 then NineDouble.hit D 4 1 5 else False
            else
              if n < 359 then
                if n < 357 then
                  if n < 356 then
                    if n = 355 then NineDouble.hit D 4 2 0 else False
                  else
                    if n = 356 then NineDouble.hit D 4 2 1 else False
                else
                  if n < 358 then
                    if n = 357 then NineDouble.hit D 4 2 2 else False
                  else
                    if n = 358 then NineDouble.hit D 4 2 3 else False
              else
                if n < 361 then
                  if n < 360 then
                    if n = 359 then NineDouble.hit D 4 2 4 else False
                  else
                    if n = 360 then NineDouble.hit D 4 2 5 else False
                else
                  if n < 362 then
                    if n = 361 then NineDouble.hit D 4 3 0 else False
                  else
                    if n < 363 then
                      if n = 362 then NineDouble.hit D 4 3 1 else False
                    else
                      if n = 363 then NineDouble.hit D 4 3 2 else False
        else
          if n < 380 then
            if n < 372 then
              if n < 368 then
                if n < 366 then
                  if n < 365 then
                    if n = 364 then NineDouble.hit D 4 3 3 else False
                  else
                    if n = 365 then NineDouble.hit D 4 3 4 else False
                else
                  if n < 367 then
                    if n = 366 then NineDouble.hit D 4 3 5 else False
                  else
                    if n = 367 then NineDouble.hit D 4 5 0 else False
              else
                if n < 370 then
                  if n < 369 then
                    if n = 368 then NineDouble.hit D 4 5 1 else False
                  else
                    if n = 369 then NineDouble.hit D 4 5 2 else False
                else
                  if n < 371 then
                    if n = 370 then NineDouble.hit D 4 5 3 else False
                  else
                    if n = 371 then NineDouble.hit D 4 5 4 else False
            else
              if n < 376 then
                if n < 374 then
                  if n < 373 then
                    if n = 372 then NineDouble.hit D 4 5 5 else False
                  else
                    if n = 373 then NineDouble.hit D 4 6 0 else False
                else
                  if n < 375 then
                    if n = 374 then NineDouble.hit D 4 6 1 else False
                  else
                    if n = 375 then NineDouble.hit D 4 6 2 else False
              else
                if n < 378 then
                  if n < 377 then
                    if n = 376 then NineDouble.hit D 4 6 3 else False
                  else
                    if n = 377 then NineDouble.hit D 4 6 4 else False
                else
                  if n < 379 then
                    if n = 378 then NineDouble.hit D 4 6 5 else False
                  else
                    if n = 379 then NineDouble.hit D 4 7 0 else False
          else
            if n < 388 then
              if n < 384 then
                if n < 382 then
                  if n < 381 then
                    if n = 380 then NineDouble.hit D 4 7 1 else False
                  else
                    if n = 381 then NineDouble.hit D 4 7 2 else False
                else
                  if n < 383 then
                    if n = 382 then NineDouble.hit D 4 7 3 else False
                  else
                    if n = 383 then NineDouble.hit D 4 7 4 else False
              else
                if n < 386 then
                  if n < 385 then
                    if n = 384 then NineDouble.hit D 4 7 5 else False
                  else
                    if n = 385 then NineDouble.route D 5 0 else False
                else
                  if n < 387 then
                    if n = 386 then NineDouble.route D 5 1 else False
                  else
                    if n = 387 then NineDouble.route D 5 2 else False
            else
              if n < 392 then
                if n < 390 then
                  if n < 389 then
                    if n = 388 then NineDouble.route D 5 3 else False
                  else
                    if n = 389 then NineDouble.route D 5 4 else False
                else
                  if n < 391 then
                    if n = 390 then NineDouble.route D 5 5 else False
                  else
                    if n = 391 then NineDouble.hit D 5 0 0 else False
              else
                if n < 394 then
                  if n < 393 then
                    if n = 392 then NineDouble.hit D 5 0 1 else False
                  else
                    if n = 393 then NineDouble.hit D 5 0 2 else False
                else
                  if n < 395 then
                    if n = 394 then NineDouble.hit D 5 0 3 else False
                  else
                    if n < 396 then
                      if n = 395 then NineDouble.hit D 5 0 4 else False
                    else
                      if n = 396 then NineDouble.hit D 5 0 5 else False
    else
      if n < 463 then
        if n < 430 then
          if n < 413 then
            if n < 405 then
              if n < 401 then
                if n < 399 then
                  if n < 398 then
                    if n = 397 then NineDouble.hit D 5 1 0 else False
                  else
                    if n = 398 then NineDouble.hit D 5 1 1 else False
                else
                  if n < 400 then
                    if n = 399 then NineDouble.hit D 5 1 2 else False
                  else
                    if n = 400 then NineDouble.hit D 5 1 3 else False
              else
                if n < 403 then
                  if n < 402 then
                    if n = 401 then NineDouble.hit D 5 1 4 else False
                  else
                    if n = 402 then NineDouble.hit D 5 1 5 else False
                else
                  if n < 404 then
                    if n = 403 then NineDouble.hit D 5 2 0 else False
                  else
                    if n = 404 then NineDouble.hit D 5 2 1 else False
            else
              if n < 409 then
                if n < 407 then
                  if n < 406 then
                    if n = 405 then NineDouble.hit D 5 2 2 else False
                  else
                    if n = 406 then NineDouble.hit D 5 2 3 else False
                else
                  if n < 408 then
                    if n = 407 then NineDouble.hit D 5 2 4 else False
                  else
                    if n = 408 then NineDouble.hit D 5 2 5 else False
              else
                if n < 411 then
                  if n < 410 then
                    if n = 409 then NineDouble.hit D 5 3 0 else False
                  else
                    if n = 410 then NineDouble.hit D 5 3 1 else False
                else
                  if n < 412 then
                    if n = 411 then NineDouble.hit D 5 3 2 else False
                  else
                    if n = 412 then NineDouble.hit D 5 3 3 else False
          else
            if n < 421 then
              if n < 417 then
                if n < 415 then
                  if n < 414 then
                    if n = 413 then NineDouble.hit D 5 3 4 else False
                  else
                    if n = 414 then NineDouble.hit D 5 3 5 else False
                else
                  if n < 416 then
                    if n = 415 then NineDouble.hit D 5 4 0 else False
                  else
                    if n = 416 then NineDouble.hit D 5 4 1 else False
              else
                if n < 419 then
                  if n < 418 then
                    if n = 417 then NineDouble.hit D 5 4 2 else False
                  else
                    if n = 418 then NineDouble.hit D 5 4 3 else False
                else
                  if n < 420 then
                    if n = 419 then NineDouble.hit D 5 4 4 else False
                  else
                    if n = 420 then NineDouble.hit D 5 4 5 else False
            else
              if n < 425 then
                if n < 423 then
                  if n < 422 then
                    if n = 421 then NineDouble.hit D 5 6 0 else False
                  else
                    if n = 422 then NineDouble.hit D 5 6 1 else False
                else
                  if n < 424 then
                    if n = 423 then NineDouble.hit D 5 6 2 else False
                  else
                    if n = 424 then NineDouble.hit D 5 6 3 else False
              else
                if n < 427 then
                  if n < 426 then
                    if n = 425 then NineDouble.hit D 5 6 4 else False
                  else
                    if n = 426 then NineDouble.hit D 5 6 5 else False
                else
                  if n < 428 then
                    if n = 427 then NineDouble.hit D 5 7 0 else False
                  else
                    if n < 429 then
                      if n = 428 then NineDouble.hit D 5 7 1 else False
                    else
                      if n = 429 then NineDouble.hit D 5 7 2 else False
        else
          if n < 446 then
            if n < 438 then
              if n < 434 then
                if n < 432 then
                  if n < 431 then
                    if n = 430 then NineDouble.hit D 5 7 3 else False
                  else
                    if n = 431 then NineDouble.hit D 5 7 4 else False
                else
                  if n < 433 then
                    if n = 432 then NineDouble.hit D 5 7 5 else False
                  else
                    if n = 433 then NineDouble.route D 6 0 else False
              else
                if n < 436 then
                  if n < 435 then
                    if n = 434 then NineDouble.route D 6 1 else False
                  else
                    if n = 435 then NineDouble.route D 6 2 else False
                else
                  if n < 437 then
                    if n = 436 then NineDouble.route D 6 3 else False
                  else
                    if n = 437 then NineDouble.route D 6 4 else False
            else
              if n < 442 then
                if n < 440 then
                  if n < 439 then
                    if n = 438 then NineDouble.route D 6 5 else False
                  else
                    if n = 439 then NineDouble.hit D 6 0 0 else False
                else
                  if n < 441 then
                    if n = 440 then NineDouble.hit D 6 0 1 else False
                  else
                    if n = 441 then NineDouble.hit D 6 0 2 else False
              else
                if n < 444 then
                  if n < 443 then
                    if n = 442 then NineDouble.hit D 6 0 3 else False
                  else
                    if n = 443 then NineDouble.hit D 6 0 4 else False
                else
                  if n < 445 then
                    if n = 444 then NineDouble.hit D 6 0 5 else False
                  else
                    if n = 445 then NineDouble.hit D 6 1 0 else False
          else
            if n < 454 then
              if n < 450 then
                if n < 448 then
                  if n < 447 then
                    if n = 446 then NineDouble.hit D 6 1 1 else False
                  else
                    if n = 447 then NineDouble.hit D 6 1 2 else False
                else
                  if n < 449 then
                    if n = 448 then NineDouble.hit D 6 1 3 else False
                  else
                    if n = 449 then NineDouble.hit D 6 1 4 else False
              else
                if n < 452 then
                  if n < 451 then
                    if n = 450 then NineDouble.hit D 6 1 5 else False
                  else
                    if n = 451 then NineDouble.hit D 6 2 0 else False
                else
                  if n < 453 then
                    if n = 452 then NineDouble.hit D 6 2 1 else False
                  else
                    if n = 453 then NineDouble.hit D 6 2 2 else False
            else
              if n < 458 then
                if n < 456 then
                  if n < 455 then
                    if n = 454 then NineDouble.hit D 6 2 3 else False
                  else
                    if n = 455 then NineDouble.hit D 6 2 4 else False
                else
                  if n < 457 then
                    if n = 456 then NineDouble.hit D 6 2 5 else False
                  else
                    if n = 457 then NineDouble.hit D 6 3 0 else False
              else
                if n < 460 then
                  if n < 459 then
                    if n = 458 then NineDouble.hit D 6 3 1 else False
                  else
                    if n = 459 then NineDouble.hit D 6 3 2 else False
                else
                  if n < 461 then
                    if n = 460 then NineDouble.hit D 6 3 3 else False
                  else
                    if n < 462 then
                      if n = 461 then NineDouble.hit D 6 3 4 else False
                    else
                      if n = 462 then NineDouble.hit D 6 3 5 else False
      else
        if n < 496 then
          if n < 479 then
            if n < 471 then
              if n < 467 then
                if n < 465 then
                  if n < 464 then
                    if n = 463 then NineDouble.hit D 6 4 0 else False
                  else
                    if n = 464 then NineDouble.hit D 6 4 1 else False
                else
                  if n < 466 then
                    if n = 465 then NineDouble.hit D 6 4 2 else False
                  else
                    if n = 466 then NineDouble.hit D 6 4 3 else False
              else
                if n < 469 then
                  if n < 468 then
                    if n = 467 then NineDouble.hit D 6 4 4 else False
                  else
                    if n = 468 then NineDouble.hit D 6 4 5 else False
                else
                  if n < 470 then
                    if n = 469 then NineDouble.hit D 6 5 0 else False
                  else
                    if n = 470 then NineDouble.hit D 6 5 1 else False
            else
              if n < 475 then
                if n < 473 then
                  if n < 472 then
                    if n = 471 then NineDouble.hit D 6 5 2 else False
                  else
                    if n = 472 then NineDouble.hit D 6 5 3 else False
                else
                  if n < 474 then
                    if n = 473 then NineDouble.hit D 6 5 4 else False
                  else
                    if n = 474 then NineDouble.hit D 6 5 5 else False
              else
                if n < 477 then
                  if n < 476 then
                    if n = 475 then NineDouble.hit D 6 7 0 else False
                  else
                    if n = 476 then NineDouble.hit D 6 7 1 else False
                else
                  if n < 478 then
                    if n = 477 then NineDouble.hit D 6 7 2 else False
                  else
                    if n = 478 then NineDouble.hit D 6 7 3 else False
          else
            if n < 487 then
              if n < 483 then
                if n < 481 then
                  if n < 480 then
                    if n = 479 then NineDouble.hit D 6 7 4 else False
                  else
                    if n = 480 then NineDouble.hit D 6 7 5 else False
                else
                  if n < 482 then
                    if n = 481 then NineDouble.route D 7 0 else False
                  else
                    if n = 482 then NineDouble.route D 7 1 else False
              else
                if n < 485 then
                  if n < 484 then
                    if n = 483 then NineDouble.route D 7 2 else False
                  else
                    if n = 484 then NineDouble.route D 7 3 else False
                else
                  if n < 486 then
                    if n = 485 then NineDouble.route D 7 4 else False
                  else
                    if n = 486 then NineDouble.route D 7 5 else False
            else
              if n < 491 then
                if n < 489 then
                  if n < 488 then
                    if n = 487 then NineDouble.hit D 7 0 0 else False
                  else
                    if n = 488 then NineDouble.hit D 7 0 1 else False
                else
                  if n < 490 then
                    if n = 489 then NineDouble.hit D 7 0 2 else False
                  else
                    if n = 490 then NineDouble.hit D 7 0 3 else False
              else
                if n < 493 then
                  if n < 492 then
                    if n = 491 then NineDouble.hit D 7 0 4 else False
                  else
                    if n = 492 then NineDouble.hit D 7 0 5 else False
                else
                  if n < 494 then
                    if n = 493 then NineDouble.hit D 7 1 0 else False
                  else
                    if n < 495 then
                      if n = 494 then NineDouble.hit D 7 1 1 else False
                    else
                      if n = 495 then NineDouble.hit D 7 1 2 else False
        else
          if n < 512 then
            if n < 504 then
              if n < 500 then
                if n < 498 then
                  if n < 497 then
                    if n = 496 then NineDouble.hit D 7 1 3 else False
                  else
                    if n = 497 then NineDouble.hit D 7 1 4 else False
                else
                  if n < 499 then
                    if n = 498 then NineDouble.hit D 7 1 5 else False
                  else
                    if n = 499 then NineDouble.hit D 7 2 0 else False
              else
                if n < 502 then
                  if n < 501 then
                    if n = 500 then NineDouble.hit D 7 2 1 else False
                  else
                    if n = 501 then NineDouble.hit D 7 2 2 else False
                else
                  if n < 503 then
                    if n = 502 then NineDouble.hit D 7 2 3 else False
                  else
                    if n = 503 then NineDouble.hit D 7 2 4 else False
            else
              if n < 508 then
                if n < 506 then
                  if n < 505 then
                    if n = 504 then NineDouble.hit D 7 2 5 else False
                  else
                    if n = 505 then NineDouble.hit D 7 3 0 else False
                else
                  if n < 507 then
                    if n = 506 then NineDouble.hit D 7 3 1 else False
                  else
                    if n = 507 then NineDouble.hit D 7 3 2 else False
              else
                if n < 510 then
                  if n < 509 then
                    if n = 508 then NineDouble.hit D 7 3 3 else False
                  else
                    if n = 509 then NineDouble.hit D 7 3 4 else False
                else
                  if n < 511 then
                    if n = 510 then NineDouble.hit D 7 3 5 else False
                  else
                    if n = 511 then NineDouble.hit D 7 4 0 else False
          else
            if n < 520 then
              if n < 516 then
                if n < 514 then
                  if n < 513 then
                    if n = 512 then NineDouble.hit D 7 4 1 else False
                  else
                    if n = 513 then NineDouble.hit D 7 4 2 else False
                else
                  if n < 515 then
                    if n = 514 then NineDouble.hit D 7 4 3 else False
                  else
                    if n = 515 then NineDouble.hit D 7 4 4 else False
              else
                if n < 518 then
                  if n < 517 then
                    if n = 516 then NineDouble.hit D 7 4 5 else False
                  else
                    if n = 517 then NineDouble.hit D 7 5 0 else False
                else
                  if n < 519 then
                    if n = 518 then NineDouble.hit D 7 5 1 else False
                  else
                    if n = 519 then NineDouble.hit D 7 5 2 else False
            else
              if n < 524 then
                if n < 522 then
                  if n < 521 then
                    if n = 520 then NineDouble.hit D 7 5 3 else False
                  else
                    if n = 521 then NineDouble.hit D 7 5 4 else False
                else
                  if n < 523 then
                    if n = 522 then NineDouble.hit D 7 5 5 else False
                  else
                    if n = 523 then NineDouble.hit D 7 6 0 else False
              else
                if n < 526 then
                  if n < 525 then
                    if n = 524 then NineDouble.hit D 7 6 1 else False
                  else
                    if n = 525 then NineDouble.hit D 7 6 2 else False
                else
                  if n < 527 then
                    if n = 526 then NineDouble.hit D 7 6 3 else False
                  else
                    if n < 528 then
                      if n = 527 then NineDouble.hit D 7 6 4 else False
                    else
                      if n = 528 then NineDouble.hit D 7 6 5 else False
theorem cutPP {P0 P1 : Prop} (bad : ¬ P0 → ¬ P1 → False) : P0 ∨ P1 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPP {P0 P1 P2 P3 P4 P5 P6 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6)) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → ¬ P4 → ¬ P5 → P6 → P7 → P8 → ¬ P9 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ ¬ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPNNNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → P2 → P3 → P4 → ¬ P5 → False) : P0 ∨ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNP {P0 P1 P2 : Prop} (bad : P0 → P1 → ¬ P2 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPPPNNNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → P6 → P7 → P8 → ¬ P9 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ ¬ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNPPNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : P0 → P1 → ¬ P2 → ¬ P3 → P4 → ¬ P5 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 ∨ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNP {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → ¬ P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : ¬ P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNPPPPNP {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop} (bad : P0 → P1 → P2 → P3 → ¬ P4 → ¬ P5 → ¬ P6 → ¬ P7 → P8 → ¬ P9 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ P6 ∨ P7 ∨ ¬ P8 ∨ P9 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (if a7 : ¬ P7 then (if a8 : P8 then (if a9 : ¬ P9 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) else (let z := a9; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))))) else (let z := a8; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNPPNP {P0 P1 P2 P3 P4 P5 P6 P7 : Prop} (bad : P0 → P1 → P2 → P3 → ¬ P4 → ¬ P5 → P6 → ¬ P7 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ P4 ∨ P5 ∨ ¬ P6 ∨ P7 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : P6 then (if a7 : ¬ P7 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6 a7)) else (let z := a7; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))))) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNNP {P0 P1 P2 P3 P4 P5 : Prop} (bad : P0 → P1 → P2 → P3 → P4 → ¬ P5 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 ∨ P5 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNNNN {P0 P1 P2 P3 P4 P5 : Prop} (bad : P0 → P1 → P2 → P3 → P4 → P5 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 ∨ ¬ P4 ∨ ¬ P5 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (if a4 : P4 then (if a5 : P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl z)))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

end Cached8101.NE825Trace
