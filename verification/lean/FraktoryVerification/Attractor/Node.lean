import FraktoryVerification.Generated.FraktoryDomain
import FraktoryVerification.Attractor.Shape
open Aeneas Aeneas.Std Result

/-!
`Node::new` と `Node::display_name` が、`models/attractor/graph.qnt` の Node の側の不変条件を、すべての入力で満たすことを示す。
定理の名前は不変条件の名前と同じにしている。

| 不変条件 | 定理 |
| --- | --- |
| `nodeIsComplete` | `nodeIsComplete` |
| `displayNameIsLabelOrId` | `displayNameIsLabelOrId` |
| `writtenTypeIsHandler` | `writtenTypeIsHandler` |
| `shapeIsGivenOrBox` | `shapeIsGivenOrBox` |

表示の名前は `String` から `&str` への `deref` を通る。`deref` は Aeneas で中身のない宣言になるので、`text` という関数の値を
返すこと（panic しないこと）を前提にする。
-/

namespace fraktory_domain.attractor.node

open node_id label.node_label shape handler.handler_type

/-- `String` の `deref` は panic せず、`text` の値を返す。 -/
def DerefIs (text : String → Str) : Prop :=
  ∀ s, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok (text s)

/-- `Node::new` は panic せず、渡した id と label をそのまま持つ。形は書かれていなければ `Box`、handler は書かれた `type`、
書かれていなければ形から決まる組み込みの handler になる。 -/
theorem new_spec (id : NodeId) (label : Option NodeLabel) (shape : Option Shape) (handler_type : Option HandlerType) :
    Node.new id label shape handler_type ⦃ n =>
      n.id = id ∧ n.label = label ∧ n.shape = shape.getD .Box ∧
      match handler_type with
      | some written => n.handler = written
      | none => ∃ built_in, Shape.handler_type (shape.getD .Box) = ok built_in ∧ n.handler = .BuiltIn built_in ⦄ := by
  unfold Node.new HandlerType.resolve
  rcases handler_type with _ | written <;> rcases shape with _ | s
  all_goals first
    | cases s <;> simp [lift, core.option.Option.unwrap_or, Shape.handler_type]
    | simp [lift, core.option.Option.unwrap_or, Shape.handler_type]

-- Quint: models/attractor/graph.qnt :: displayNameIsLabelOrId
/-- 表示の名前は、label があれば label、なければ id。 -/
theorem displayNameIsLabelOrId (text : String → Str) (hderef : DerefIs text) (id : NodeId) (label : Option NodeLabel)
    (shape : Option Shape) (handler_type : Option HandlerType) :
    Node.new id label shape handler_type ⦃ n =>
      Node.display_name n = ok (match label with | some written => text written | none => text id) ⦄ := by
  apply WP.spec_mono (new_spec id label shape handler_type)
  rintro n ⟨hid, hlabel, -, -⟩
  unfold Node.display_name NodeLabel.as_str NodeId.as_str
  rw [hlabel, hid]
  cases label <;> exact hderef _

-- Quint: models/attractor/graph.qnt :: nodeIsComplete
/-- id と、書かれた label が空でなければ、表示の名前も空でない。形と handler は `Option` でない型の値なので必ずあり、
その値は `shapeIsGivenOrBox` と `new_spec` が決める。 -/
theorem nodeIsComplete (text : String → Str) (hderef : DerefIs text) (id : NodeId) (label : Option NodeLabel)
    (shape : Option Shape) (handler_type : Option HandlerType)
    (hid : (text id).length ≠ 0) (hlabel : ∀ written, label = some written → (text written).length ≠ 0) :
    Node.new id label shape handler_type ⦃ n =>
      ∃ shown, Node.display_name n = ok shown ∧ shown.length ≠ 0 ⦄ := by
  apply WP.spec_mono (displayNameIsLabelOrId text hderef id label shape handler_type)
  intro n hn
  refine ⟨_, hn, ?_⟩
  cases label with
  | none => exact hid
  | some written => exact hlabel written rfl

-- Quint: models/attractor/graph.qnt :: writtenTypeIsHandler
/-- `type` を書いたら、形によらず、その値が handler になる。 -/
theorem writtenTypeIsHandler (id : NodeId) (label : Option NodeLabel) (shape : Option Shape) (written : HandlerType) :
    Node.new id label shape (some written) ⦃ n => n.handler = written ⦄ :=
  WP.spec_mono (new_spec id label shape (some written)) fun _ hn => hn.2.2.2

-- Quint: models/attractor/graph.qnt :: shapeIsGivenOrBox
/-- 形は、書いたら書いたとおり、書かなければ `Box`。 -/
theorem shapeIsGivenOrBox (id : NodeId) (label : Option NodeLabel) (shape : Option Shape)
    (handler_type : Option HandlerType) :
    Node.new id label shape handler_type ⦃ n =>
      (∀ given, shape = some given → n.shape = given) ∧ (shape = none → n.shape = .Box) ⦄ := by
  apply WP.spec_mono (new_spec id label shape handler_type)
  rintro n ⟨-, -, hshape, -⟩
  constructor
  · rintro given rfl
    exact hshape
  · rintro rfl
    exact hshape

end fraktory_domain.attractor.node
