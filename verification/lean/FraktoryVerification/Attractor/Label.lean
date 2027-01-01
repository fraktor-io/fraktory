import FraktoryVerification.Generated.FraktoryDomain
open Aeneas Aeneas.Std Result

/-!
`NodeLabel::parse` と `EdgeLabel::parse` が、空の文字列だけを拒むことを示す。
`models/attractor/graph.qnt` は「label の "" は label がないこと」とだけ決めている。書かれた label が空でないことは、
`Node.lean` の `nodeIsComplete` の前提になる。

`str::is_empty` と `String` の `From<&str>` は Aeneas で中身のない宣言になるので、その振る舞いを前提にした形で示す。
-/

namespace fraktory_domain.attractor.label

/-- `is_empty` が `b` を返し、`String` の `from` が `s` を返すなら、`parse` は panic せず、空のときだけ `Empty` で拒み、
空でなければその文字列をそのまま持つ label を返す。 -/
theorem node_label.NodeLabel.parse_spec (text : Str) (b : Bool) (s : String)
    (hempty : core.str.Str.is_empty text = ok b)
    (hfrom : alloc.string.String.Insts.CoreConvertFromShared0Str.from text = ok s) :
    node_label.NodeLabel.parse text = ok (if b then .Err .Empty else .Ok s) := by
  unfold node_label.NodeLabel.parse
  cases b <;> simp [hempty, hfrom]

/-- `NodeLabel.parse_spec` と同じ規則が `EdgeLabel::parse` にも成り立つ。 -/
theorem edge_label.EdgeLabel.parse_spec (text : Str) (b : Bool) (s : String)
    (hempty : core.str.Str.is_empty text = ok b)
    (hfrom : alloc.string.String.Insts.CoreConvertFromShared0Str.from text = ok s) :
    edge_label.EdgeLabel.parse text = ok (if b then .Err .Empty else .Ok s) := by
  unfold edge_label.EdgeLabel.parse
  cases b <;> simp [hempty, hfrom]

end fraktory_domain.attractor.label
