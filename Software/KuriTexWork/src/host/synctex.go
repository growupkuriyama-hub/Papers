package main

// SyncTeX データ（.synctex.gz）の読み取りと双方向検索。
// 形式は TeX Live の synctex(5) に基づく。公式 synctex コマンドとの照合テストを tests に含む。

import (
	"bufio"
	"compress/gzip"
	"errors"
	"math"
	"os"
	"path"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

const spPerBP = 65781.76 // 1bp = 65781.76sp

type stBox struct {
	tag, line     int32
	h, v, w, t, d float64 // 基準点・幅・高さ・深さ
	horiz         bool
	parent        int32
	nodes         []stNode
}

type stNode struct {
	tag, line int32
	h         float64
	glue      bool
}

type syncTeX struct {
	unit    float64 // 1単位あたりの bp
	offset  float64 // DVI/XDV 出力時の 1 インチ
	pages   map[int][]stBox
	files   map[int32]string // 作品内ファイルの tag → 相対パス
	maxPage int
}

type stRect struct {
	Page int     `json:"page"`
	X    float64 `json:"x"`
	Y    float64 `json:"y"` // ページ上端から
	W    float64 `json:"w"`
	H    float64 `json:"h"`
}

func loadSyncTeX(name, workID string, project []string) (*syncTeX, error) {
	f, err := os.Open(name)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	z, err := gzip.NewReader(bufio.NewReader(f))
	if err != nil {
		return nil, err
	}
	// 長いパスから照合する（sub/main.tex と main.tex の取り違え防止）
	proj := append([]string(nil), project...)
	sort.Slice(proj, func(i, j int) bool { return len(proj[i]) > len(proj[j]) })
	inputs := map[int32]string{}

	s := &syncTeX{pages: map[int][]stBox{}, files: map[int32]string{}}
	unit, mag, output := 1.0, 1000.0, "pdf"
	sc := bufio.NewScanner(z)
	sc.Buffer(make([]byte, 1<<16), 1<<22)
	page := 0
	var cur []stBox
	stack := []int32{}
	lastV := 0.0
	inForm := 0

	for sc.Scan() {
		l := strings.TrimRight(sc.Text(), "\r")
		if l == "" {
			continue
		}
		if page == 0 {
			if k, v, ok := strings.Cut(l, ":"); ok {
				switch k {
				case "Input":
					addInput(inputs, v)
				case "Magnification":
					if x, e := strconv.ParseFloat(v, 64); e == nil && x > 0 {
						mag = x
					}
				case "Unit":
					if x, e := strconv.ParseFloat(v, 64); e == nil && x > 0 {
						unit = x
					}
				case "Output":
					output = strings.TrimSpace(v)
				}
			}
			if l[0] == '{' {
				page, _ = strconv.Atoi(l[1:])
				cur, stack, inForm, lastV = nil, stack[:0], 0, 0
			}
			continue
		}
		switch l[0] {
		case '}':
			s.pages[page] = cur
			s.maxPage = max(s.maxPage, page)
			page = 0
		case '<':
			inForm++
		case '>':
			inForm--
		case 'I':
			if v, ok := strings.CutPrefix(l, "Input:"); ok {
				addInput(inputs, v)
			}
		case ']', ')':
			if len(stack) > 0 {
				stack = stack[:len(stack)-1]
			}
		case '[', '(', 'h', 'v', 'k', 'g', '$', 'x', 'r':
			tag, line, a, ok := parseRecord(l[1:], &lastV)
			if !ok || inForm > 0 {
				if l[0] == '[' || l[0] == '(' {
					stack = append(stack, -1)
				}
				continue
			}
			parent := int32(-1)
			if len(stack) > 0 {
				parent = stack[len(stack)-1]
			}
			if strings.IndexByte("[(hv", l[0]) >= 0 {
				b := stBox{tag: tag, line: line, h: a[0], v: a[1], w: a[2], t: a[3], d: a[4], horiz: l[0] == '(' || l[0] == 'h', parent: parent}
				if b.w < 0 {
					b.h, b.w = b.h+b.w, -b.w
				}
				cur = append(cur, b)
				if l[0] == '[' || l[0] == '(' {
					stack = append(stack, int32(len(cur)-1))
				} else if parent >= 0 {
					cur[parent].nodes = append(cur[parent].nodes, stNode{tag, line, a[0], false}, stNode{tag, line, a[0] + a[2], false})
				}
				continue
			}
			if parent >= 0 {
				cur[parent].nodes = append(cur[parent].nodes, stNode{tag, line, a[0], l[0] == 'g' || l[0] == 'k'})
			}
		}
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}
	if len(s.pages) == 0 {
		return nil, errors.New("empty synctex data")
	}
	for tag, in := range inputs {
		if rel := matchInput(in, workID, proj); rel != "" {
			s.files[tag] = rel
		}
	}
	s.unit = unit * mag / 1000 / spPerBP
	if output != "pdf" {
		s.offset = 72
	}
	return s, nil
}

func addInput(m map[int32]string, v string) {
	if t, p, ok := strings.Cut(v, ":"); ok {
		if n, err := strconv.Atoi(t); err == nil {
			m[int32(n)] = p
		}
	}
}

// matchInput は SyncTeX 内の絶対パスを作品内の相対パスに対応づける。
// Windows ではパスの文字コードが環境により異なるため、末尾の一致で判定する。
// カレントディレクトリからの入力は「…/./main.tex」の形で記録される。
func matchInput(in, workID string, project []string) string {
	in = strings.ReplaceAll(in, "\\", "/")
	if i := strings.LastIndex(in, "/./"); i >= 0 {
		in = path.Clean(in[i+3:])
	} else if strings.HasPrefix(in, "./") {
		in = path.Clean(in)
	} else if filepath.IsAbs(in) || strings.Contains(in, ":/") {
		// 「/./」を付けない処理系向け: …/works/<id>/<相対パス> の末尾一致
		low := strings.ToLower(in)
		for _, p := range project {
			if strings.HasSuffix(low, strings.ToLower("/works/"+workID+"/"+p)) {
				return p
			}
		}
		return "" // TeX 本体側のファイル
	}
	for _, p := range project {
		if in == p {
			return p
		}
	}
	return ""
}

// parseRecord は「tag,line[,col]:h,v[:W,H,D]」を読む。v の「=」は直前の値と同じ意味。
func parseRecord(s string, lastV *float64) (tag, line int32, a [5]float64, ok bool) {
	head, rest, found := strings.Cut(s, ":")
	if !found {
		return
	}
	p := strings.SplitN(head, ",", 3)
	if len(p) < 2 {
		return
	}
	t, e1 := strconv.Atoi(p[0])
	n, e2 := strconv.Atoi(p[1])
	if e1 != nil || e2 != nil {
		return
	}
	pos, size, _ := strings.Cut(rest, ":")
	hs, vs, found := strings.Cut(pos, ",")
	if !found {
		return
	}
	a[0], e1 = strconv.ParseFloat(hs, 64)
	if vs == "=" {
		a[1] = *lastV
	} else {
		a[1], e2 = strconv.ParseFloat(vs, 64)
		*lastV = a[1]
	}
	if e1 != nil || e2 != nil {
		return
	}
	for i, x := range strings.SplitN(size, ",", 3) {
		a[2+i], _ = strconv.ParseFloat(x, 64)
	}
	return int32(t), int32(n), a, true
}

// edit: PDF 上の位置（bp、ページ左上原点）→ 原稿の行
func (s *syncTeX) edit(page int, x, y float64) (file string, line int, ok bool) {
	boxes := s.pages[page]
	h, v := (x-s.offset)/s.unit, (y-s.offset)/s.unit
	type cand struct {
		i    int
		dist float64
		size float64
	}
	var cs []cand
	for i := range boxes {
		b := &boxes[i]
		if !b.horiz || len(b.nodes) == 0 || b.w <= 0 {
			continue
		}
		dx := math.Max(0, math.Max(b.h-h, h-(b.h+b.w)))
		dy := math.Max(0, math.Max((b.v-b.t)-v, v-(b.v+b.d)))
		cs = append(cs, cand{i, dx + 3*dy, b.w * (b.t + b.d + 1)})
	}
	// 位置を含む最小の hbox を優先し、含むものが無ければ最も近いもの
	sort.SliceStable(cs, func(a, b int) bool {
		if cs[a].dist != cs[b].dist {
			return cs[a].dist < cs[b].dist
		}
		return cs[a].size < cs[b].size
	})
	for _, c := range cs {
		best, bd := stNode{}, math.Inf(1)
		right := boxes[c.i].h + boxes[c.i].w - 0.5/s.unit
		for _, n := range boxes[c.i].nodes {
			if s.files[n.tag] == "" {
				continue
			}
			// 行末の余白（段落終わりの伸縮空白）は空行側の行番号を持つため、本文がある限り選ばない
			if n.glue && n.h >= right && !math.IsInf(bd, 1) {
				continue
			}
			// 文字の右端で記録されるノードがあるため、同距離なら右側を採る
			if d := math.Abs(n.h - h); d < bd || (d == bd && n.h >= h) {
				best, bd = n, d
			}
		}
		if !math.IsInf(bd, 1) {
			return s.files[best.tag], int(best.line), true
		}
		// 見出し番号・目次など、クラス側が作った箱は外側の箱の行を使う
		for i := int32(c.i); i >= 0; i = boxes[i].parent {
			if f := s.files[boxes[i].tag]; f != "" {
				return f, int(boxes[i].line), true
			}
		}
	}
	return "", 0, false
}

// view: 原稿の行 → PDF 上の範囲
func (s *syncTeX) view(file string, line int) (int, []stRect) {
	var tag []int32
	for t, f := range s.files {
		if f == file {
			tag = append(tag, t)
		}
	}
	has := func(t int32) bool {
		for _, x := range tag {
			if x == t {
				return true
			}
		}
		return false
	}
	// 組版結果を持つ行のうち、指定行に最も近い行（同距離なら後の行）
	best, bd := 0, math.MaxInt
	for _, boxes := range s.pages {
		for i := range boxes {
			for _, n := range boxes[i].nodes {
				if has(n.tag) {
					d := int(n.line) - line
					if d < 0 {
						d = -d*2 + 1
					} else {
						d *= 2
					}
					if d < bd {
						best, bd = int(n.line), d
					}
				}
			}
		}
	}
	if bd == math.MaxInt || bd > 400 {
		return 0, nil
	}
	out := []stRect{}
	for p := 1; p <= s.maxPage; p++ {
		boxes := s.pages[p]
		for i := range boxes {
			b := &boxes[i]
			if !b.horiz {
				continue
			}
			lo, hi := math.Inf(1), math.Inf(-1)
			prev := b.h
			for _, n := range b.nodes {
				if has(n.tag) && int(n.line) == best {
					lo, hi = math.Min(lo, math.Min(prev, n.h)), math.Max(hi, n.h)
				}
				prev = n.h
			}
			if hi < lo || b.t+b.d <= 0 {
				continue
			}
			lo, hi = math.Max(lo, b.h), math.Min(hi, b.h+b.w)
			if hi <= lo {
				hi = lo + 2/s.unit
			}
			out = append(out, stRect{p, lo*s.unit + s.offset, (b.v-b.t)*s.unit + s.offset, (hi - lo) * s.unit, (b.t + b.d) * s.unit})
			if len(out) >= 400 {
				return best, out
			}
		}
	}
	return best, out
}
