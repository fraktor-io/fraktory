import FraktoryVerification.Tooling.PackageCohesion
open Aeneas Aeneas.Std Result

/-!
# `package_cohesion::find_violations` の証明

末端を20件より多く直下に置くディレクトリと、その中の5件より多いファイルが共有する接頭辞を挙げる判断（#285）の証明。

翻訳元の Quint のモデルは `models/tooling/package_cohesion_limits.qnt` で、定理の名前はその不変条件の名前に合わせる。
末端と親の規則（`RoleRule`）は `PackageCohesion.lean` のものを使い、直下の末端（`directLeaves`）と接頭辞を共有する
ファイル（`prefixMembers`）は Rust の関数を参照せずにここに直接書く。件数は上限の20と5ではなく、違反になる最小の
21と6で書く。
-/

namespace fraktory_tool_decision.PackageCohesionLimits

open PackageCohesion package_cohesion.classify package_cohesion.cohesion_violation package_cohesion.find_violations
  package_cohesion.inventory_gap package_cohesion.prefix package_cohesion.role package_cohesion.source_root
  package_cohesion.tracked_path

/-- `p` は、ディレクトリ `d` の直下にある。`d` と、その後の `/` の先に、`/` は無い。 -/
def DirectlyIn (d p : Bytes) : Prop := d ++ [47#u8] <+: p ∧ 47#u8 ∉ p.drop (d.length + 1)

/-- `p` は、ディレクトリ `d` の直下の末端。 -/
def DirectLeaf (d : Bytes) (all : List Bytes) (p : Bytes) : Prop := RoleRule p all .Leaf ∧ DirectlyIn d p

instance (d p : Bytes) : Decidable (DirectlyIn d p) := by unfold DirectlyIn; infer_instance
instance (d : Bytes) (all : List Bytes) (p : Bytes) : Decidable (DirectLeaf d all p) := by
  unfold DirectLeaf; infer_instance

/-- ディレクトリ `d` の直下の末端を、追跡しているパスの順に1回ずつ拾った列。 -/
def directLeaves (d : Bytes) (all : List Bytes) : List Bytes := all.filter fun p => DirectLeaf d all p

/-- ディレクトリ `d` の直下の `p` の名前から、末尾の `.rs` を除いたもの。 -/
def stem (d p : Bytes) : Bytes := (p.drop (d.length + 1)).take (p.length - d.length - 4)

/-- `p` は `d` の直下の末端で、名前が `k` と `_` の後にも続く。`k` も続きも空ではない。 -/
def Splits (d k : Bytes) (all : List Bytes) (p : Bytes) : Prop :=
  DirectLeaf d all p ∧ k ≠ [] ∧ k ++ [95#u8] <+: stem d p ∧ k.length + 1 < (stem d p).length

/-- `p` は `d` の直下の末端か親で、名前が `k` そのもの。 -/
def Heads (d k : Bytes) (all : List Bytes) (p : Bytes) : Prop :=
  (RoleRule p all .Leaf ∨ RoleRule p all .Parent) ∧ DirectlyIn d p ∧ stem d p = k

instance (d k : Bytes) (all : List Bytes) (p : Bytes) : Decidable (Splits d k all p) := by
  unfold Splits; infer_instance
instance (d k : Bytes) (all : List Bytes) (p : Bytes) : Decidable (Heads d k all p) := by
  unfold Heads; infer_instance

/-- ディレクトリ `d` で接頭辞 `k` を共有するファイルを、追跡しているパスの順に1回ずつ拾った列。 -/
def prefixMembers (d k : Bytes) (all : List Bytes) : List Bytes :=
  all.filter fun p => Splits d k all p ∨ Heads d k all p

/-- 違反の接頭辞。 -/
def prefixOf (v : CohesionViolation) : Option Bytes := v.name_prefix.map (·.val)

/-- 全パスのバイト長に1ずつ足した総和、つまり `git ls-tree -rz --name-only` の出力（パスごとに NUL を1つ足す）の
長さが、`usize` に収まる。パスの全部がメモリにあれば必ず成り立つ。違反の数がこの長さを超えないので、違反の列も
`usize` に収まる。 -/
def Fits (all : List Bytes) : Prop := (all.map (·.length + 1)).sum ≤ Std.Usize.max

/-- パスの並びのバイト列。 -/
def bytesOf (ps : alloc.vec.Vec TrackedPath) : List Bytes := ps.val.map (·.bytes.val)

/-! ## ディレクトリの補題 -/

theorem directly_in_iff {d p : Bytes} : DirectlyIn d p ↔ ∃ file, p = d ++ 47#u8 :: file ∧ 47#u8 ∉ file := by
  constructor
  · rintro ⟨⟨file, rfl⟩, h⟩
    refine ⟨file, by simp, ?_⟩
    rwa [List.drop_left' (by simp)] at h
  · rintro ⟨file, rfl, h⟩
    refine ⟨⟨file, by simp⟩, ?_⟩
    rw [show d ++ 47#u8 :: file = (d ++ [47#u8]) ++ file by simp, List.drop_left' (by simp)]
    exact h

/-- パスを直下に置くディレクトリは、1つしかない。 -/
theorem directory_unique {d d' p : Bytes} (h : DirectlyIn d p) (h' : DirectlyIn d' p) : d = d' := by
  have shorter : ∀ {d d' p : Bytes}, DirectlyIn d p → DirectlyIn d' p → ¬ d.length < d'.length := by
    rintro d d' p ⟨_, hn⟩ ⟨hp', _⟩ hlt
    apply hn
    obtain ⟨t, rfl⟩ := hp'
    rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
    simp
  have hlen : d.length = d'.length := by
    have := shorter h h'
    have := shorter h' h
    omega
  have hp := (List.prefix_append d [47#u8]).trans h.1
  have hp' := (List.prefix_append d' [47#u8]).trans h'.1
  exact (List.prefix_of_prefix_length_le hp hp' (by omega)).eq_of_length hlen

/-- 末端のパスには、必ず `/` がある。 -/
theorem leaf_has_slash {p : Bytes} {all : List Bytes} (h : RoleRule p all .Leaf) : 47#u8 ∈ p :=
  h.1.2.2.subset (by decide)

theorem directory_len_spec (path : Slice Std.U8) :
    directory_len path ⦃ n => n.val ≤ path.val.length ∧
      (47#u8 ∈ path.val → DirectlyIn (path.val.take n.val) path.val) ⦄ := by
  unfold directory_len directory_len_loop
  dsimp only
  apply loop.spec_decr_nat (fun (e : Std.Usize) => e.val)
    (fun (e : Std.Usize) => e.val ≤ path.val.length ∧ 47#u8 ∉ path.val.drop e.val)
  · rintro e ⟨hle, hnone⟩
    unfold directory_len_loop.body
    split
    · step as ⟨ e1, he1 ⟩
      have hlt : e1.val < path.val.length := by scalar_tac
      step as ⟨ c, hc ⟩
      have hdrop : path.val.drop e1.val = path.val[e1.val] :: path.val.drop e.val := by
        rw [List.drop_eq_getElem_cons hlt]
        congr 2
        scalar_tac
      split
      · rename_i h47
        simp only [WP.spec_ok]
        refine ⟨by omega, fun _ => directly_in_iff.mpr ⟨path.val.drop e.val, ?_, hnone⟩⟩
        conv_lhs => rw [← List.take_append_drop e1.val path.val, hdrop]
        rw [← hc, h47]
      · rename_i h47
        simp only [WP.spec_ok]
        refine ⟨by omega, ?_, by scalar_tac⟩
        rw [hdrop, List.mem_cons]
        rintro (h | h)
        · exact h47 (hc.trans h.symm)
        · exact hnone h
    · simp only [WP.spec_ok]
      refine ⟨by scalar_tac, fun hmem => absurd hmem ?_⟩
      have : e.val = 0 := by scalar_tac
      simpa [this] using hnone
  · simp [Slice.len]

theorem directory_len_eq {d : Bytes} {path : Slice Std.U8} (h : DirectlyIn d path.val) :
    directory_len path ⦃ n => n.val = d.length ∧ n.val < path.val.length ⦄ := by
  apply WP.spec_mono (directory_len_spec path)
  rintro n ⟨hle, hdir⟩
  have hd := directory_unique h (hdir (h.1.subset (by simp)))
  have hlen := h.1.length_le
  have : d.length = n.val := by rw [hd, List.length_take]; omega
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  omega

theorem stem_eq {d s : Bytes} : stem d (d ++ 47#u8 :: (s ++ rsSuffix)) = s := by
  unfold stem
  rw [show d ++ 47#u8 :: (s ++ rsSuffix) = (d ++ [47#u8]) ++ (s ++ rsSuffix) by simp, List.drop_left' (by simp),
    List.take_left' (by simp [rsSuffix])]

/-- `.rs` で終わるパスは、ディレクトリ、`/`、名前、`.rs` をつないだもの。 -/
theorem directly_in_iff_stem {d p : Bytes} (hrs : rsSuffix <:+ p) :
    DirectlyIn d p ↔ p = d ++ 47#u8 :: (stem d p ++ rsSuffix) ∧ 47#u8 ∉ stem d p := by
  constructor
  · intro h
    obtain ⟨file, rfl, hno⟩ := directly_in_iff.mp h
    have hfile : rsSuffix <:+ file := by
      rcases Nat.lt_or_ge file.length 3 with hlt | hge
      · have hs : 47#u8 :: file <:+ rsSuffix :=
          List.suffix_of_suffix_length_le (List.suffix_append _ _) hrs (by simp [rsSuffix]; omega)
        exact absurd (hs.subset (by simp : 47#u8 ∈ 47#u8 :: file)) (by decide)
      · exact List.suffix_of_suffix_length_le hrs
          ((List.suffix_cons _ _).trans (List.suffix_append _ _)) (by simpa [rsSuffix] using hge)
    obtain ⟨s, rfl⟩ := hfile
    rw [stem_eq]
    exact ⟨rfl, fun hs => hno (List.mem_append_left _ hs)⟩
  · rintro ⟨hp, hno⟩
    refine directly_in_iff.mpr ⟨_, hp, ?_⟩
    rw [List.mem_append, not_or]
    exact ⟨hno, by decide⟩

/-- 名前を `_` で分けた末端の形。 -/
theorem splits_shape {d k p : Bytes} {all : List Bytes} (h : Splits d k all p) :
    ∃ rest, rest ≠ [] ∧ 47#u8 ∉ k ∧ p = d ++ 47#u8 :: (k ++ 95#u8 :: (rest ++ rsSuffix)) := by
  obtain ⟨hp, hno⟩ := (directly_in_iff_stem h.1.1.1.2.1).mp h.1.2
  obtain ⟨rest, hrest⟩ := h.2.2.1
  have hlen := h.2.2.2
  rw [← hrest] at hp hno hlen
  refine ⟨rest, ?_, fun hk => hno (by simp [hk]), by simpa using hp⟩
  rintro rfl
  simp at hlen

/-! ## 関数ごとの仕様 -/

theorem same_start_spec (p o : Slice Std.U8) (m : Std.Usize) :
    gate.bytes.holds_range_at p 0#usize o 0#usize m ⦃ b => b = true ↔
      m.val ≤ p.val.length ∧ m.val ≤ o.val.length ∧ p.val.take m.val = o.val.take m.val ⦄ := by
  apply WP.spec_mono (Gate.holds_range_at_exact_spec p 0#usize o 0#usize m)
  intro b hb
  rw [hb]
  unfold Gate.HoldsRangeAt
  constructor
  · rintro ⟨_, hmo, hmp, hall⟩
    have hmp' : m.val ≤ p.val.length := by simpa using hmp
    refine ⟨hmp', hmo, List.ext_getElem (by simp; omega) fun k hk hk' => ?_⟩
    simp only [List.length_take] at hk hk'
    simpa using hall k (by simp; omega) (by simp; omega) (by simp; omega)
  · rintro ⟨hmp, hmo, he⟩
    refine ⟨by simp, hmo, by simpa using hmp, fun k ht hp hk => ?_⟩
    have hkm : k < m.val := by simpa using hk
    have := List.getElem_of_eq he (i := k) (by simp; omega)
    simpa using this

theorem directory_spec (p : TrackedPath) (h : 47#u8 ∈ p.bytes.val) :
    p.directory ⦃ d => DirectlyIn d.val p.bytes.val ⦄ := by
  unfold TrackedPath.directory
  step as ⟨ path, hpath ⟩
  apply WP.spec_bind (directory_len_spec path)
  rintro n ⟨hle, hdir⟩
  apply WP.spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ (by scalar_tac))
  rintro s hs
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by simp))
  intro d hd
  have : d.val = path.val.take n.val := by
    have : d.val = s.val := by rw [hd]; rfl
    simp_all [List.slice]
  rw [this, ← hpath]
  exact hdir (hpath ▸ h)

/-- `other` がディレクトリ `d` の直下にあるとき、`is_beside` は、`p` も `d` の直下にあるかを返す。 -/
theorem is_beside_spec (p other : TrackedPath) {d : Bytes} (hd : DirectlyIn d other.bytes.val)
    (h : 47#u8 ∈ p.bytes.val) : p.is_beside other ⦃ b => b = true ↔ DirectlyIn d p.bytes.val ⦄ := by
  have hother : 47#u8 ∈ other.bytes.val := hd.1.subset (by simp)
  unfold TrackedPath.is_beside
  step as ⟨ path, hpath ⟩
  step as ⟨ o, ho ⟩
  apply WP.spec_bind (directory_len_spec o)
  rintro m ⟨hm, hdirm⟩
  apply WP.spec_bind (directory_len_spec path)
  rintro n ⟨hn, hdirn⟩
  rw [← ho] at hd hother
  rw [← hpath] at h ⊢
  have hdm : d = o.val.take m.val := directory_unique hd (hdirm hother)
  have hiff : DirectlyIn d path.val ↔ path.val.take n.val = o.val.take m.val :=
    ⟨fun hp => (directory_unique (hdirn h) hp).trans hdm, fun he => hdm ▸ he ▸ hdirn h⟩
  rw [hiff]
  split
  · rename_i hnm
    have hnm' : n.val = m.val := by rw [hnm]
    apply WP.spec_mono (same_start_spec path o m)
    intro b hb
    rw [hb, hnm']
    exact ⟨fun h => h.2.2, fun h => ⟨by omega, hm, h⟩⟩
  · rename_i hnm
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro he
    have := congrArg List.length he
    simp only [List.length_take] at this
    exact hnm (by scalar_tac)

theorem clone_eq (p : TrackedPath) :
    package_cohesion.tracked_path.TrackedPath.Insts.CoreCloneClone.clone p = ok p := by
  obtain ⟨s, hs, rfl⟩ := returns (Slice.clone_spec (s := p.bytes.slice) (clone := core.clone.CloneU8.clone) (by simp))
  simp [package_cohesion.tracked_path.TrackedPath.Insts.CoreCloneClone.clone, alloc.vec.CloneVec.clone, hs]

theorem is_leaf_spec (r : Role) : r.is_leaf ⦃ b => b = true ↔ r = .Leaf ⦄ := by
  cases r <;> simp [Role.is_leaf, WP.spec_ok]

/-- `roles` は、`tracked` の同じ位置のパスに、規則に合う役割を付けている。 -/
def Classifies (tracked : Slice TrackedPath) (roles : List Role) : Prop :=
  roles.length = tracked.val.length ∧
  ∀ i (h : i < tracked.val.length) (h' : i < roles.length),
    RoleRule tracked.val[i].bytes.val (paths tracked) roles[i]

theorem leaf_role_iff {tracked : Slice TrackedPath} {roles : List Role} (h : Classifies tracked roles) {i : Nat}
    (hi : i < tracked.val.length) (hi' : i < roles.length) :
    roles[i] = .Leaf ↔ RoleRule tracked.val[i].bytes.val (paths tracked) .Leaf :=
  ⟨fun he => he ▸ h.2 i hi hi', fun hr => (exactlyOneRule _ _).unique (h.2 i hi hi') hr⟩

/-- 位置 `i` のパスまで見た列は、`i` の手前まで見た列の後に、そのパスを足したもの。 -/
theorem take_succ_paths {tracked : Slice TrackedPath} {i : Nat} (h : i < tracked.val.length) :
    (paths tracked).take (i + 1) = (paths tracked).take i ++ [tracked.val[i].bytes.val] := by
  rw [List.take_succ_eq_append_getElem (by simpa [paths] using h)]
  simp [paths]

theorem leaves_beside_spec {path : TrackedPath} {tracked : Slice TrackedPath} {roles : Slice Role} {d : Bytes}
    (hroles : Classifies tracked roles.val) (hd : DirectlyIn d path.bytes.val) :
    leaves_beside path tracked roles ⦃ ps => bytesOf ps = directLeaves d (paths tracked) ⦄ := by
  unfold leaves_beside leaves_beside_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec TrackedPath × Std.Usize) => tracked.length - s.2.val)
    (fun (s : alloc.vec.Vec TrackedPath × Std.Usize) => s.2.val ≤ tracked.val.length ∧
      bytesOf s.1 = ((paths tracked).take s.2.val).filter fun p => DirectLeaf d (paths tracked) p)
  · rintro ⟨ps, i⟩ ⟨hle, hps⟩
    dsimp only at hle hps ⊢
    unfold leaves_beside_loop.body
    dsimp only
    split
    · have hi : i.val < tracked.val.length := by scalar_tac
      have hi' : i.val < roles.val.length := hroles.1 ▸ hi
      have hlen : ps.val.length ≤ i.val := by
        have := congrArg List.length hps
        have hfilter := List.length_filter_le (fun p => decide (DirectLeaf d (paths tracked) p))
          ((paths tracked).take i.val)
        simp only [bytesOf, List.length_map] at this
        rw [List.length_take] at hfilter
        omega
      have next : ∀ (qs : alloc.vec.Vec TrackedPath) (n : Std.Usize), n.val = i.val + 1 →
          bytesOf qs = bytesOf ps ++ [tracked.val[i.val].bytes.val].filter
            (fun p => DirectLeaf d (paths tracked) p) →
          n.val ≤ tracked.val.length ∧
          bytesOf qs = ((paths tracked).take n.val).filter (fun p => DirectLeaf d (paths tracked) p) ∧
          tracked.length - n.val < tracked.length - i.val := by
        intro qs n hn hqs
        refine ⟨by omega, ?_, by scalar_tac⟩
        rw [hqs, hps, hn, take_succ_paths hi, List.filter_append]
      step as ⟨ r, hr ⟩
      apply WP.spec_bind (is_leaf_spec r)
      intro b hb
      rw [hr, leaf_role_iff hroles hi hi'] at hb
      split
      · have hleaf := hb.mp ‹_›
        step as ⟨ t, ht ⟩
        rw [← ht] at hleaf next
        apply WP.spec_bind (is_beside_spec t path hd (leaf_has_slash hleaf))
        intro b1 hb1
        split
        · have hin : DirectLeaf d (paths tracked) t.bytes.val := ⟨hleaf, hb1.mp ‹_›⟩
          obtain ⟨qs, hpush, hqs⟩ := returns (alloc.vec.Vec.push_spec ps t (by scalar_tac))
          simp only [clone_eq, hpush, bind_ok]
          step as ⟨ n, hn ⟩
          exact next qs n hn (by simp [bytesOf, hqs, hin])
        · have hout : ¬ DirectLeaf d (paths tracked) t.bytes.val := fun h => ‹¬ _› (hb1.mpr h.2)
          step as ⟨ n, hn ⟩
          exact next ps n hn (by simp [hout])
      · have hout : ¬ DirectLeaf d (paths tracked) tracked.val[i.val].bytes.val := fun h => ‹¬ _› (hb.mpr h.1)
        step as ⟨ n, hn ⟩
        exact next ps n hn (by simp [hout])
    · simp only [WP.spec_ok]
      rw [hps, List.take_of_length_le (by simp [paths]; scalar_tac)]
      rfl
  · simp [bytesOf]

/-- 位置 `i` のパスが末端で、同じディレクトリの直下の末端がそれより前に無いときだけ `true` を返す。 -/
theorem opens_directory_spec {tracked : Slice TrackedPath} {roles : Slice Role} (i : Std.Usize)
    (hroles : Classifies tracked roles.val) (hi : i.val < tracked.val.length) :
    opens_directory tracked roles i ⦃ b => b = true ↔
      ∃ d, DirectLeaf d (paths tracked) tracked.val[i.val].bytes.val ∧
        ∀ q ∈ (paths tracked).take i.val, ¬ DirectLeaf d (paths tracked) q ⦄ := by
  have hi' : i.val < roles.val.length := hroles.1 ▸ hi
  unfold opens_directory opens_directory_loop
  step as ⟨ r, hr ⟩
  apply WP.spec_bind (is_leaf_spec r)
  intro b hb
  rw [hr, leaf_role_iff hroles hi hi'] at hb
  split
  · have hleaf := hb.mp ‹_›
    obtain ⟨_, _, hd⟩ := returns (directory_spec tracked.val[i.val] (leaf_has_slash hleaf))
    generalize hdir : (alloc.vec.Vec.val _ : Bytes) = d at hd
    have hiff : (∃ d, DirectLeaf d (paths tracked) tracked.val[i.val].bytes.val ∧
        ∀ q ∈ (paths tracked).take i.val, ¬ DirectLeaf d (paths tracked) q) ↔
        ∀ q ∈ (paths tracked).take i.val, ¬ DirectLeaf d (paths tracked) q :=
      ⟨fun ⟨_, h, hq⟩ => directory_unique h.2 hd ▸ hq, fun hq => ⟨d, ⟨hleaf, hd⟩, hq⟩⟩
    rw [hiff]
    apply loop.spec_decr_nat (fun (j : Std.Usize) => i.val - j.val)
      (fun (j : Std.Usize) => j.val ≤ i.val ∧
        ∀ q ∈ (paths tracked).take j.val, ¬ DirectLeaf d (paths tracked) q)
    · rintro j ⟨hle, hpre⟩
      unfold opens_directory_loop.body
      split
      · have hji : j.val < i.val := by scalar_tac
        have hj : j.val < tracked.val.length := by omega
        have hj' : j.val < roles.val.length := hroles.1 ▸ hj
        have next : ∀ n : Std.Usize, n.val = j.val + 1 →
            ¬ DirectLeaf d (paths tracked) tracked.val[j.val].bytes.val →
            n.val ≤ i.val ∧ (∀ q ∈ (paths tracked).take n.val, ¬ DirectLeaf d (paths tracked) q) ∧
            i.val - n.val < i.val - j.val := by
          intro n hn hout
          refine ⟨by omega, ?_, by omega⟩
          rw [hn, take_succ_paths hj]
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hpre q hq
          · exact List.mem_singleton.mp hq ▸ hout
        step as ⟨ r1, hr1 ⟩
        apply WP.spec_bind (is_leaf_spec r1)
        intro b1 hb1
        rw [hr1, leaf_role_iff hroles hj hj'] at hb1
        split
        · have hleaf1 := hb1.mp ‹_›
          step as ⟨ t, ht ⟩
          step as ⟨ u, hu ⟩
          rw [← ht] at hleaf1 next
          apply WP.spec_bind (is_beside_spec t u (hu ▸ hd) (leaf_has_slash hleaf1))
          intro b2 hb2
          split
          · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_forall, not_not]
            refine ⟨t.bytes.val, ?_, hleaf1, hb2.mp ‹_›⟩
            rw [ht]
            exact List.mem_take_iff_getElem.mpr ⟨j.val, by simp [paths]; omega, by simp [paths]⟩
          · step as ⟨ n, hn ⟩
            exact next n hn fun h => ‹¬ _› (hb2.mpr h.2)
        · step as ⟨ n, hn ⟩
          exact next n hn fun h => ‹¬ _› (hb1.mpr h.1)
      · simp only [WP.spec_ok, true_iff]
        have : j.val = i.val := by scalar_tac
        exact this ▸ hpre
    · simp
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨_, h, _⟩
    exact ‹¬ _› (hb.mpr h.1)

/-! ## 接頭辞の関数の仕様

パスの中の位置 `e` は、ディレクトリ `d`、`/`、接頭辞 `k` をつないだ長さ `d.length + 1 + k.length` のとき、`k` の直後の
`_` を指す。
-/

theorem splits_take {d k p : Bytes} {all : List Bytes} (h : Splits d k all p) :
    d.length + 1 + k.length + 4 < p.length ∧
    p.take (d.length + 1 + k.length) = d ++ 47#u8 :: k ∧
    p.take (d.length + 1 + k.length + 1) = d ++ 47#u8 :: (k ++ [95#u8]) := by
  obtain ⟨rest, hrest, _, hp⟩ := splits_shape h
  have hpos := List.length_pos_iff.mpr hrest
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]
    simp [rsSuffix]
    omega
  · rw [hp, show d ++ 47#u8 :: (k ++ 95#u8 :: (rest ++ rsSuffix)) = (d ++ 47#u8 :: k) ++ 95#u8 :: (rest ++ rsSuffix)
      by simp]
    exact List.take_left' (by simp; omega)
  · rw [hp, show d ++ 47#u8 :: (k ++ 95#u8 :: (rest ++ rsSuffix)) =
      (d ++ 47#u8 :: (k ++ [95#u8])) ++ (rest ++ rsSuffix) by simp]
    exact List.take_left' (by simp; omega)

/-- 先頭が `d`、`/`、`k`、`_` の末端は、続きがあれば `k` で分かれる。 -/
theorem splits_of_take {d d' k p : Bytes} {all : List Bytes} (hleaf : RoleRule p all .Leaf) (hd : DirectlyIn d' p)
    (hlen : d'.length = d.length) (hk : k ≠ []) (hlt : d.length + 1 + k.length + 4 < p.length)
    (htake : p.take (d.length + 1 + k.length + 1) = d ++ 47#u8 :: (k ++ [95#u8])) : Splits d k all p := by
  have hdd : d' = d := by
    obtain ⟨t, ht⟩ := (List.prefix_append d' [47#u8]).trans hd.1
    have h1 : p.take d.length = d' := by rw [← ht]; exact List.take_left' hlen
    have h2 := congrArg (List.take d.length) htake
    rw [List.take_take, Nat.min_eq_left (by omega), List.take_left' rfl] at h2
    exact h1.symm.trans h2
  subst hdd
  obtain ⟨hp, hno⟩ := (directly_in_iff_stem hleaf.1.2.1).mp hd
  have hplen := congrArg List.length hp
  simp only [List.length_append, List.length_cons, rsSuffix, List.length_nil] at hplen
  refine ⟨⟨hleaf, hd⟩, hk, ?_, by omega⟩
  obtain ⟨t, ht⟩ : d' ++ 47#u8 :: (k ++ [95#u8]) <+: p := htake ▸ List.take_prefix _ _
  have : k ++ [95#u8] ++ t = stem d' p ++ rsSuffix := by
    have := ht.trans hp
    simpa using this
  exact List.prefix_of_prefix_length_le ⟨t, this⟩ (List.prefix_append _ _) (by simp; omega)

/-- 接頭辞を共有する末端かは、`_` までの先頭が同じかで決まる。 -/
theorem splits_iff_take {d d' k o p : Bytes} {all : List Bytes} (ho : Splits d k all o) (hleaf : RoleRule p all .Leaf)
    (hd : DirectlyIn d' p) : Splits d k all p ↔ d.length + 1 + k.length + 4 < p.length ∧ d'.length = d.length ∧
      p.take (d.length + 1 + k.length + 1) = o.take (d.length + 1 + k.length + 1) := by
  rw [(splits_take ho).2.2]
  constructor
  · intro h
    exact ⟨(splits_take h).1, congrArg _ (directory_unique hd h.1.2), (splits_take h).2.2⟩
  · rintro ⟨hlt, hlen, htake⟩
    exact splits_of_take hleaf hd hlen ho.2.1 hlt htake

/-- 接頭辞そのものが名前のファイルかは、`.rs` の前が同じかで決まる。 -/
theorem named_iff_take {d k o p : Bytes} {all : List Bytes} (ho : Splits d k all o) (hrs : rsSuffix <:+ p) :
    DirectlyIn d p ∧ stem d p = k ↔
      p.length = d.length + 1 + k.length + 3 ∧ p.take (d.length + 1 + k.length) = o.take (d.length + 1 + k.length) := by
  obtain ⟨_, _, hno, _⟩ := splits_shape ho
  rw [(splits_take ho).2.1]
  constructor
  · rintro ⟨hd, rfl⟩
    have hp := ((directly_in_iff_stem hrs).mp hd).1
    generalize hs : stem d p = s at hp
    rw [hp]
    refine ⟨by simp [rsSuffix]; omega, ?_⟩
    rw [show d ++ 47#u8 :: (s ++ rsSuffix) = (d ++ 47#u8 :: s) ++ rsSuffix by simp]
    exact List.take_left' (by simp; omega)
  · rintro ⟨hlen, htake⟩
    have hp : p = d ++ 47#u8 :: (k ++ rsSuffix) := by
      have hdrop := List.suffix_iff_eq_drop.mp hrs
      rw [show p.length - rsSuffix.length = d.length + 1 + k.length by simp [rsSuffix]; omega] at hdrop
      conv_lhs => rw [← List.take_append_drop (d.length + 1 + k.length) p, htake, ← hdrop]
      simp
    have hstem : stem d p = k := by rw [hp, stem_eq]
    exact ⟨(directly_in_iff_stem hrs).mpr ⟨by rw [hstem]; exact hp, hstem ▸ hno⟩, hstem⟩

/-- 末端の中の位置 `e` は、`_` を指し、両側に何かがあるときだけ、名前を分ける。 -/
theorem splits_index {d p : Bytes} {all : List Bytes} (h : DirectLeaf d all p) {e : Nat} (he : e < p.length) :
    (∃ k, e = d.length + 1 + k.length ∧ Splits d k all p) ↔
      p[e] = 95#u8 ∧ d.length + 1 < e ∧ 4 < p.length - e := by
  constructor
  · rintro ⟨k, rfl, hk⟩
    obtain ⟨rest, _, _, hp⟩ := splits_shape hk
    have hpos := List.length_pos_iff.mpr hk.2.1
    have := (splits_take hk).1
    exact ⟨List.getElem_of_append (l₁ := d ++ 47#u8 :: k) (by simpa using hp) (by simp; omega), by omega, by omega⟩
  · rintro ⟨h95, hlt, hmore⟩
    have hp := ((directly_in_iff_stem h.1.1.2.1).mp h.2).1
    have hplen := congrArg List.length hp
    simp only [List.length_append, List.length_cons, rsSuffix, List.length_nil] at hplen
    have hklen : ((p.take e).drop (d.length + 1)).length = e - (d.length + 1) := by simp; omega
    have hdir : p.take (d.length + 1) = d ++ [47#u8] := by
      obtain ⟨t, ht⟩ := h.2.1
      rw [← ht]
      exact List.take_left' (by simp)
    have htake : p.take e = d ++ 47#u8 :: (p.take e).drop (d.length + 1) := by
      conv_lhs => rw [← List.take_append_drop (d.length + 1) (p.take e), List.take_take, Nat.min_eq_left (by omega),
        hdir]
      simp
    have he' : e = d.length + 1 + ((p.take e).drop (d.length + 1)).length := by omega
    refine ⟨_, he', splits_of_take h.1 h.2 rfl ?_ (by omega) ?_⟩
    · exact List.length_pos_iff.mp (by omega)
    · rw [← he', List.take_succ_eq_append_getElem he, h95]
      conv_lhs => rw [htake]
      simp

theorem splits_at_spec {p : TrackedPath} {d : Bytes} {all : List Bytes} (h : DirectLeaf d all p.bytes.val)
    (e : Std.Usize) : p.splits_at e ⦃ b => b = true ↔
      ∃ k, e.val = d.length + 1 + k.length ∧ Splits d k all p.bytes.val ⦄ := by
  unfold TrackedPath.splits_at
  step as ⟨ path, hpath ⟩
  rw [← hpath] at h ⊢
  have out : ¬ e.val < path.val.length → ¬ ∃ k, e.val = d.length + 1 + k.length ∧ Splits d k all path.val := by
    rintro hge ⟨k, hk, hs⟩
    have := (splits_take hs).1
    omega
  split
  · have he : e.val < path.val.length := by scalar_tac
    rw [splits_index h he]
    step as ⟨ c, hc ⟩
    split
    · rename_i h95
      apply WP.spec_bind (directory_len_eq h.2)
      rintro n ⟨hn, hnlt⟩
      step as ⟨ n1, hn1 ⟩
      have h95' : path.val[e.val] = 95#u8 := hc.symm.trans h95
      split
      · step as ⟨ r, hr ⟩
        simp only [decide_eq_true_eq, h95', true_and]
        constructor
        · intro hlt
          constructor <;> scalar_tac
        · rintro ⟨_, hlt⟩
          scalar_tac
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
        intro _ hlt
        scalar_tac
    · rename_i h95
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
      exact fun h => absurd (hc.trans h) h95
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact out (by scalar_tac)

theorem prefix_spec {p : TrackedPath} {d k : Bytes} {all : List Bytes} (h : Splits d k all p.bytes.val)
    {e : Std.Usize} (he : e.val = d.length + 1 + k.length) : p.prefix e ⦃ v => v.val = k ⦄ := by
  unfold TrackedPath.prefix
  step as ⟨ path, hpath ⟩
  rw [← hpath] at h
  have htake := splits_take h
  apply WP.spec_bind (directory_len_eq h.1.2)
  rintro n ⟨hn, hnlt⟩
  step as ⟨ n1, hn1 ⟩
  apply WP.spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ (by scalar_tac) (by scalar_tac))
  rintro s ⟨hs, _⟩
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by simp))
  intro v hv
  have hvs : v.val = s.val := by rw [hv]; rfl
  rw [hvs, hs, hn1, hn, he, List.slice, ← List.drop_take, htake.2.1]
  simp

theorem continues_spec {p o : TrackedPath} {d k : Bytes} {all : List Bytes} (ho : Splits d k all o.bytes.val)
    {e : Std.Usize} (he : e.val = d.length + 1 + k.length) (hleaf : RoleRule p.bytes.val all .Leaf) :
    p.continues o e ⦃ b => b = true ↔ Splits d k all p.bytes.val ⦄ := by
  obtain ⟨_, _, hd⟩ := returns (directory_spec p (leaf_has_slash hleaf))
  rw [splits_iff_take ho hleaf hd]
  generalize (alloc.vec.Vec.val _ : Bytes) = d' at hd
  unfold TrackedPath.continues
  step as ⟨ path, hpath ⟩
  step as ⟨ other, hother ⟩
  rw [← hpath] at hd ⊢
  rw [← hother] at ho ⊢
  have holen := (splits_take ho).1
  split
  · step as ⟨ r, hr ⟩
    split
    · apply WP.spec_bind (directory_len_eq hd)
      rintro n ⟨hn, _⟩
      apply WP.spec_bind (directory_len_eq ho.1.2)
      rintro m ⟨hm, _⟩
      split
      · rename_i hnm
        step as ⟨ e1, he1 ⟩
        apply WP.spec_mono (same_start_spec path other e1)
        intro b hb
        rw [hb, he1, he]
        have : n.val = m.val := by rw [hnm]
        exact ⟨fun h => ⟨by scalar_tac, by omega, h.2.2⟩, fun h => ⟨by omega, by omega, h.2.2⟩⟩
      · rename_i hnm
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨_, hlen, _⟩
        exact hnm (by scalar_tac)
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨hlt, _⟩
      scalar_tac
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨hlt, _⟩
    scalar_tac

theorem is_head_of_spec {p o : TrackedPath} {d k : Bytes} {all : List Bytes} (ho : Splits d k all o.bytes.val)
    {e : Std.Usize} (he : e.val = d.length + 1 + k.length) (hrs : rsSuffix <:+ p.bytes.val) :
    p.is_head_of o e ⦃ b => b = true ↔ DirectlyIn d p.bytes.val ∧ stem d p.bytes.val = k ⦄ := by
  rw [named_iff_take ho hrs]
  unfold TrackedPath.is_head_of
  step as ⟨ path, hpath ⟩
  step as ⟨ other, hother ⟩
  rw [← hpath]
  rw [← hother] at ho ⊢
  have holen := (splits_take ho).1
  split
  · step as ⟨ r, hr ⟩
    split
    · apply WP.spec_mono (same_start_spec path other e)
      intro b hb
      rw [hb, he]
      exact ⟨fun h => ⟨by scalar_tac, h.2.2⟩, fun h => ⟨by omega, by omega, h.2⟩⟩
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨hlen, _⟩
      scalar_tac
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨hlen, _⟩
    scalar_tac

theorem shares_prefix_spec {p o : TrackedPath} {d k : Bytes} {all : List Bytes} (ho : Splits d k all o.bytes.val)
    {e : Std.Usize} (he : e.val = d.length + 1 + k.length) {r : Role} (hr : RoleRule p.bytes.val all r) :
    shares_prefix p r o e ⦃ b => b = true ↔ Splits d k all p.bytes.val ∨ Heads d k all p.bytes.val ⦄ := by
  have other : r ≠ .Leaf → r ≠ .Parent → ¬ (Splits d k all p.bytes.val ∨ Heads d k all p.bytes.val) := by
    rintro hl hp (h | ⟨h | h, _⟩)
    · exact hl ((exactlyOneRule _ _).unique hr h.1.1)
    · exact hl ((exactlyOneRule _ _).unique hr h)
    · exact hp ((exactlyOneRule _ _).unique hr h)
  unfold shares_prefix
  cases r with
  | Leaf =>
    dsimp only
    apply WP.spec_bind (continues_spec ho he hr)
    intro b hb
    split
    · simp only [WP.spec_ok, true_iff]
      exact .inl (hb.mp ‹_›)
    · apply WP.spec_mono (is_head_of_spec ho he hr.1.2.1)
      intro b1 hb1
      rw [hb1, or_iff_right (mt hb.mpr ‹_›)]
      exact ⟨fun h => ⟨.inl hr, h⟩, fun h => h.2⟩
  | Parent =>
    dsimp only
    apply WP.spec_mono (is_head_of_spec ho he hr.1.2.1)
    intro b hb
    rw [hb, or_iff_right fun h => Role.noConfusion ((exactlyOneRule _ _).unique hr h.1.1)]
    exact ⟨fun h => ⟨.inr hr, h⟩, fun h => h.2⟩
  | _ => simpa [WP.spec_ok] using other (by simp) (by simp)

theorem sharing_prefix_spec {o : TrackedPath} {tracked : Slice TrackedPath} {roles : Slice Role} {d k : Bytes}
    (hroles : Classifies tracked roles.val) (ho : Splits d k (paths tracked) o.bytes.val) {e : Std.Usize}
    (he : e.val = d.length + 1 + k.length) :
    sharing_prefix o e tracked roles ⦃ ps => bytesOf ps = prefixMembers d k (paths tracked) ⦄ := by
  unfold sharing_prefix sharing_prefix_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec TrackedPath × Std.Usize) => tracked.length - s.2.val)
    (fun (s : alloc.vec.Vec TrackedPath × Std.Usize) => s.2.val ≤ tracked.val.length ∧ s.1.val.length ≤ s.2.val ∧
      bytesOf s.1 = ((paths tracked).take s.2.val).filter fun p =>
        Splits d k (paths tracked) p ∨ Heads d k (paths tracked) p)
  · rintro ⟨ps, i⟩ ⟨hle, hlen, hps⟩
    dsimp only at hle hlen hps ⊢
    unfold sharing_prefix_loop.body
    dsimp only
    split
    · have hi : i.val < tracked.val.length := by scalar_tac
      have hi' : i.val < roles.val.length := hroles.1 ▸ hi
      step as ⟨ t, ht ⟩
      step as ⟨ r, hr ⟩
      have hrule := hroles.2 i.val hi hi'
      rw [← ht, ← hr] at hrule
      apply WP.spec_bind (shares_prefix_spec ho he hrule)
      intro b hb
      split
      · obtain ⟨qs, hpush, hqs⟩ := returns (alloc.vec.Vec.push_spec ps t (by scalar_tac))
        simp only [clone_eq, hpush, bind_ok]
        step as ⟨ n, hn ⟩
        refine ⟨by omega, by rw [hqs]; simp; omega, ?_, by scalar_tac⟩
        rw [hn, take_succ_paths hi, List.filter_append, ← hps, ← ht]
        simp [bytesOf, hqs, hb.mp ‹_›]
      · step as ⟨ n, hn ⟩
        refine ⟨by omega, by omega, ?_, by scalar_tac⟩
        rw [hn, take_succ_paths hi, List.filter_append, ← hps, ← ht]
        simp [mt hb.mpr ‹_›]
    · simp only [WP.spec_ok]
      rw [hps, List.take_of_length_le (by simp [paths]; scalar_tac)]
      rfl
  · simp [bytesOf]

/-- 位置 `i` のパスより前に、同じ接頭辞で分かれる末端が無いときだけ `true` を返す。 -/
theorem opens_prefix_spec {tracked : Slice TrackedPath} {roles : Slice Role} {d k : Bytes} {i e : Std.Usize}
    (hroles : Classifies tracked roles.val) (hi : i.val < tracked.val.length)
    (ho : Splits d k (paths tracked) tracked.val[i.val].bytes.val) (he : e.val = d.length + 1 + k.length) :
    opens_prefix tracked roles i e ⦃ b => b = true ↔
      ∀ q ∈ (paths tracked).take i.val, ¬ Splits d k (paths tracked) q ⦄ := by
  unfold opens_prefix opens_prefix_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => i.val - j.val)
    (fun (j : Std.Usize) => j.val ≤ i.val ∧ ∀ q ∈ (paths tracked).take j.val, ¬ Splits d k (paths tracked) q)
  · rintro j ⟨hle, hpre⟩
    unfold opens_prefix_loop.body
    split
    · have hji : j.val < i.val := by scalar_tac
      have hj : j.val < tracked.val.length := by omega
      have hj' : j.val < roles.val.length := hroles.1 ▸ hj
      have next : ∀ n : Std.Usize, n.val = j.val + 1 →
          ¬ Splits d k (paths tracked) tracked.val[j.val].bytes.val →
          n.val ≤ i.val ∧ (∀ q ∈ (paths tracked).take n.val, ¬ Splits d k (paths tracked) q) ∧
          i.val - n.val < i.val - j.val := by
        intro n hn hout
        refine ⟨by omega, ?_, by omega⟩
        rw [hn, take_succ_paths hj]
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hpre q hq
        · exact List.mem_singleton.mp hq ▸ hout
      step as ⟨ r, hr ⟩
      apply WP.spec_bind (is_leaf_spec r)
      intro b hb
      rw [hr, leaf_role_iff hroles hj hj'] at hb
      split
      · have hleaf := hb.mp ‹_›
        step as ⟨ t, ht ⟩
        step as ⟨ u, hu ⟩
        rw [← ht] at hleaf next
        apply WP.spec_bind (continues_spec (hu ▸ ho) he hleaf)
        intro b1 hb1
        split
        · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_forall, not_not]
          refine ⟨t.bytes.val, ?_, hb1.mp ‹_›⟩
          rw [ht]
          exact List.mem_take_iff_getElem.mpr ⟨j.val, by simp [paths]; omega, by simp [paths]⟩
        · step as ⟨ n, hn ⟩
          exact next n hn (mt hb1.mpr ‹_›)
      · step as ⟨ n, hn ⟩
        exact next n hn fun h => ‹¬ _› (hb.mpr h.1.1)
    · simp only [WP.spec_ok, true_iff]
      have : j.val = i.val := by scalar_tac
      exact this ▸ hpre
  · simp

/-- 位置 `n` の手前まで見たときに、違反の列が満たすこと。 -/
structure FoundUpTo (all : List Bytes) (n : Nat) (vs : List CohesionViolation) : Prop where
  members : ∀ v ∈ vs, bytesOf v.members = directLeaves v.directory.val all ∧ prefixOf v = none
  limit : ∀ d, (∃ v ∈ vs, v.directory.val = d) ↔
    21 ≤ (directLeaves d all).length ∧ ∃ q ∈ all.take n, DirectLeaf d all q
  once : (vs.map (·.directory.val)).Nodup

theorem find_violations_loop_spec (tracked : Slice TrackedPath) (roles : alloc.vec.Vec Role)
    (hroles : Classifies tracked roles.val) :
    find_violations_loop tracked roles (alloc.vec.Vec.new CohesionViolation) 0#usize ⦃ vs =>
      vs.val.length ≤ tracked.val.length ∧ FoundUpTo (paths tracked) tracked.val.length vs.val ⦄ := by
  unfold find_violations_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec CohesionViolation × Std.Usize) => tracked.length - s.2.val)
    (fun (s : alloc.vec.Vec CohesionViolation × Std.Usize) => s.2.val ≤ tracked.val.length ∧
      s.1.val.length ≤ s.2.val ∧ FoundUpTo (paths tracked) s.2.val s.1.val)
  · rintro ⟨vs, i⟩ ⟨hle, hlen, hmembers, hlimit, honce⟩
    dsimp only at hle hlen hmembers hlimit honce ⊢
    unfold find_violations_loop.body
    dsimp only
    split
    · have hi : i.val < tracked.val.length := by scalar_tac
      -- 違反を足さないとき。`i` のパスが入るディレクトリは、上限の内か、もう調べてある。
      have skip : ∀ n : Std.Usize, n.val = i.val + 1 →
          (∀ d, DirectLeaf d (paths tracked) tracked.val[i.val].bytes.val →
            21 ≤ (directLeaves d (paths tracked)).length →
            ∃ q ∈ (paths tracked).take i.val, DirectLeaf d (paths tracked) q) →
          n.val ≤ tracked.val.length ∧ vs.val.length ≤ n.val ∧ FoundUpTo (paths tracked) n.val vs.val ∧
          tracked.length - n.val < tracked.length - i.val := by
        intro n hn hseen
        refine ⟨by omega, by omega, ⟨hmembers, fun d => ?_, honce⟩, by scalar_tac⟩
        rw [hlimit, hn, take_succ_paths hi]
        refine and_congr_right fun hmany => ⟨fun ⟨q, hq, h⟩ => ⟨q, List.mem_append_left _ hq, h⟩, ?_⟩
        rintro ⟨q, hq, h⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact ⟨q, hq, h⟩
        · exact hseen d (List.mem_singleton.mp hq ▸ h) hmany
      apply WP.spec_bind (opens_directory_spec i (by simpa [alloc.vec.Vec.deref] using hroles) hi)
      intro b hb
      split
      · obtain ⟨d, hleaf, hfirst⟩ := hb.mp ‹_›
        step as ⟨ t, ht ⟩
        rw [← ht] at hleaf skip
        obtain ⟨ps, hbeside, hps⟩ := returns (leaves_beside_spec (path := t) (roles := alloc.vec.Vec.deref roles)
          (by simpa [alloc.vec.Vec.deref] using hroles) hleaf.2)
        simp only [hbeside, bind_ok]
        have hcount : ps.val.length = (directLeaves d (paths tracked)).length := by rw [← hps]; simp [bytesOf]
        split
        · rename_i hover
          have hover' : 21 ≤ ps.val.length := by
            have : (20#usize : Std.Usize) < alloc.vec.Vec.len ps := by simpa [LEAF_LIMIT] using hover
            scalar_tac
          obtain ⟨dir, hdirectory, hdir⟩ := returns (directory_spec t (leaf_has_slash hleaf.1))
          have hdir' : dir.val = d := directory_unique hdir hleaf.2
          obtain ⟨ws, hpush, hws⟩ := returns (alloc.vec.Vec.push_spec vs ⟨dir, none, ps⟩ (by scalar_tac))
          simp only [hdirectory, CohesionViolation.new, hpush, bind_ok]
          step as ⟨ n, hn ⟩
          have hnew : ¬ ∃ v ∈ vs.val, v.directory.val = d := by
            rw [hlimit]
            rintro ⟨_, q, hq, h⟩
            exact hfirst q hq h
          refine ⟨by omega, by rw [hws]; simp; omega, ⟨?_, fun d' => ?_, ?_⟩, by scalar_tac⟩
          · intro v hv
            rw [hws] at hv
            rcases List.mem_append.mp hv with hv | hv
            · exact hmembers v hv
            · rw [List.mem_singleton.mp hv]
              exact ⟨hdir' ▸ hps, rfl⟩
          · rw [hws, hn, take_succ_paths hi, ← ht]
            constructor
            · rintro ⟨v, hv, rfl⟩
              rcases List.mem_append.mp hv with hv | hv
              · obtain ⟨hmany, q, hq, h⟩ := (hlimit _).mp ⟨v, hv, rfl⟩
                exact ⟨hmany, q, List.mem_append_left _ hq, h⟩
              · rw [List.mem_singleton.mp hv]
                exact ⟨by rw [hdir', ← hcount]; exact hover', _, List.mem_append_right _ (by simp), hdir' ▸ hleaf⟩
            · rintro ⟨hmany, q, hq, h⟩
              rcases List.mem_append.mp hq with hq | hq
              · obtain ⟨v, hv, hd⟩ := (hlimit d').mpr ⟨hmany, q, hq, h⟩
                exact ⟨v, List.mem_append_left _ hv, hd⟩
              · exact ⟨⟨dir, none, ps⟩, List.mem_append_right _ (by simp),
                  directory_unique hdir (List.mem_singleton.mp hq ▸ h).2⟩
          · rw [hws, List.map_append, List.nodup_append]
            refine ⟨honce, by simp, ?_⟩
            rintro a ha _ hb rfl
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
            exact hnew ⟨v, hv, by simpa [hdir'] using hb⟩
        · rename_i hwithin
          step as ⟨ n, hn ⟩
          refine skip n hn fun d' h hmany => absurd hmany ?_
          rw [directory_unique h.2 hleaf.2, ← hcount]
          have : ¬ (20#usize : Std.Usize) < alloc.vec.Vec.len ps := by simpa [LEAF_LIMIT] using hwithin
          scalar_tac
      · step as ⟨ n, hn ⟩
        refine skip n hn fun d h _ => ?_
        by_contra hnone
        exact ‹¬ _› (hb.mpr ⟨d, h, fun q hq hqd => hnone ⟨q, hq, hqd⟩⟩)
    · simp only [WP.spec_ok]
      have : i.val = tracked.val.length := by scalar_tac
      exact ⟨by omega, this ▸ ⟨hmembers, hlimit, honce⟩⟩
  · refine ⟨by simp, by simp, ?_, ?_, ?_⟩ <;> simp

/-- 接頭辞の違反の列が、見た接頭辞（`Seen`）のうち上限を超えるものとちょうど一致する。 -/
structure PrefixesFound (all : List Bytes) (Seen : Bytes → Bytes → Prop) (vs : List CohesionViolation) : Prop where
  members : ∀ v ∈ vs, ∃ k, prefixOf v = some k ∧ bytesOf v.members = prefixMembers v.directory.val k all
  limit : ∀ d k, (∃ v ∈ vs, v.directory.val = d ∧ prefixOf v = some k) ↔
    6 ≤ (prefixMembers d k all).length ∧ Seen d k
  once : (vs.map fun v => (v.directory.val, prefixOf v)).Nodup

/-- 新しく見た接頭辞がどれも上限の内なら、違反は増えない。 -/
theorem PrefixesFound.skip {all : List Bytes} {Seen Seen' : Bytes → Bytes → Prop} {vs : List CohesionViolation}
    (h : PrefixesFound all Seen vs) (hmono : ∀ d k, Seen d k → Seen' d k)
    (hnew : ∀ d k, Seen' d k → 6 ≤ (prefixMembers d k all).length → Seen d k) : PrefixesFound all Seen' vs :=
  ⟨h.members, fun d k => (h.limit d k).trans
    ⟨fun ⟨h6, hs⟩ => ⟨h6, hmono d k hs⟩, fun ⟨h6, hs⟩ => ⟨h6, hnew d k hs h6⟩⟩, h.once⟩

/-- 初めて見た接頭辞が上限を超えるなら、その違反を足す。 -/
theorem PrefixesFound.push {all : List Bytes} {Seen Seen' : Bytes → Bytes → Prop} {vs : List CohesionViolation}
    (h : PrefixesFound all Seen vs) {v : CohesionViolation} {k : Bytes} (hk : prefixOf v = some k)
    (hm : bytesOf v.members = prefixMembers v.directory.val k all)
    (h6 : 6 ≤ (prefixMembers v.directory.val k all).length) (hfirst : ¬ Seen v.directory.val k)
    (hseen : ∀ d k', Seen' d k' ↔ Seen d k' ∨ (v.directory.val = d ∧ k = k')) : PrefixesFound all Seen' (vs ++ [v]) := by
  refine ⟨fun w hw => ?_, fun d k' => ?_, ?_⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact h.members w hw
    · exact List.mem_singleton.mp hw ▸ ⟨k, hk, hm⟩
  · simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, h.limit, hk, hseen,
      Option.some.injEq, and_or_left]
    exact or_congr_right ⟨fun h' => ⟨h'.1 ▸ h'.2 ▸ h6, h'⟩, fun h' => h'.2⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.once, by simp, ?_⟩
    rintro a ha _ hb rfl
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq, hk] at hb
    exact hfirst ((h.limit _ _).mp ⟨w, hw, hb⟩).2

/-- 位置 `n` の手前までの末端が持つ接頭辞。 -/
def SeenBefore (all : List Bytes) (n : Nat) (d k : Bytes) : Prop := ∃ q ∈ all.take n, Splits d k all q

theorem seen_succ {tracked : Slice TrackedPath} {i : Nat} (hi : i < tracked.val.length) {d k : Bytes} :
    SeenBefore (paths tracked) (i + 1) d k ↔
      SeenBefore (paths tracked) i d k ∨ Splits d k (paths tracked) tracked.val[i].bytes.val := by
  simp only [SeenBefore, take_succ_paths hi, List.mem_append, List.mem_singleton, or_and_right, exists_or,
    exists_eq_left]

theorem splits_unique {d d' k k' p : Bytes} {all : List Bytes} (h : Splits d k all p) (h' : Splits d' k' all p)
    (hlen : d.length + 1 + k.length = d'.length + 1 + k'.length) : d = d' ∧ k = k' := by
  have hd := directory_unique h.1.2 h'.1.2
  subst hd
  have := (splits_take h).2.1.symm.trans (hlen ▸ (splits_take h').2.1)
  exact ⟨rfl, by simpa using this⟩

theorem add_violations_of_spec {tracked : Slice TrackedPath} {roles : Slice Role} {i : Std.Usize}
    (hroles : Classifies tracked roles.val) (hi : i.val < tracked.val.length)
    (hleaf : RoleRule tracked.val[i.val].bytes.val (paths tracked) .Leaf) {vs0 : alloc.vec.Vec CohesionViolation}
    {ds ps0 : List CohesionViolation} (h0 : vs0.val = ds ++ ps0)
    (hfound : PrefixesFound (paths tracked) (SeenBefore (paths tracked) i.val) ps0)
    (hfit : vs0.val.length + tracked.val[i.val].bytes.val.length ≤ Std.Usize.max) :
    add_violations_of vs0 tracked roles i ⦃ vs =>
      vs.val.length ≤ vs0.val.length + tracked.val[i.val].bytes.val.length ∧
      ∃ ps, vs.val = ds ++ ps ∧ PrefixesFound (paths tracked) (SeenBefore (paths tracked) (i.val + 1)) ps ⦄ := by
  unfold add_violations_of
  step as ⟨ t, ht ⟩
  rw [← ht] at hleaf hfit ⊢
  obtain ⟨_, _, hdir⟩ := returns (directory_spec t (leaf_has_slash hleaf))
  generalize (alloc.vec.Vec.val _ : Bytes) = d at hdir
  unfold add_violations_of_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec CohesionViolation × Std.Usize) => t.bytes.val.length - s.2.val)
    (fun (s : alloc.vec.Vec CohesionViolation × Std.Usize) => s.2.val ≤ t.bytes.val.length ∧
      s.1.val.length ≤ vs0.val.length + s.2.val ∧ ∃ ps, s.1.val = ds ++ ps ∧
      PrefixesFound (paths tracked) (fun d k => SeenBefore (paths tracked) i.val d k ∨
        (d.length + 1 + k.length < s.2.val ∧ Splits d k (paths tracked) t.bytes.val)) ps)
  · rintro ⟨vs, e⟩ ⟨hle, hlen, ps, hps, hinv⟩
    dsimp only at hle hlen hps hinv ⊢
    unfold add_violations_of_loop.body
    step as ⟨ s, hs ⟩
    split
    · have he : e.val < t.bytes.val.length := by scalar_tac
      -- `e` の直前で終わる接頭辞が、無いか、上限の内か、もう見てあるとき。
      have skip : ∀ n : Std.Usize, n.val = e.val + 1 → (∀ d' k', e.val = d'.length + 1 + k'.length →
            Splits d' k' (paths tracked) t.bytes.val → 6 ≤ (prefixMembers d' k' (paths tracked)).length →
            SeenBefore (paths tracked) i.val d' k') →
          n.val ≤ t.bytes.val.length ∧ vs.val.length ≤ vs0.val.length + n.val ∧
          (∃ ps, vs.val = ds ++ ps ∧ PrefixesFound (paths tracked) (fun d k => SeenBefore (paths tracked) i.val d k ∨
            (d.length + 1 + k.length < n.val ∧ Splits d k (paths tracked) t.bytes.val)) ps) ∧
          t.bytes.val.length - n.val < t.bytes.val.length - e.val := by
        intro n hn hold
        refine ⟨by omega, by omega, ⟨ps, hps, hinv.skip ?_ ?_⟩, by omega⟩
        · rintro d' k' (h | ⟨h, hk⟩)
          · exact .inl h
          · exact .inr ⟨by omega, hk⟩
        · rintro d' k' (h | ⟨h, hk⟩) h6
          · exact .inl h
          · by_cases hlt : d'.length + 1 + k'.length < e.val
            · exact .inr ⟨hlt, hk⟩
            · exact .inl (hold d' k' (by omega) hk h6)
      apply WP.spec_bind (splits_at_spec ⟨hleaf, hdir⟩ e)
      intro b hb
      split
      · obtain ⟨k, hek, hk⟩ := hb.mp ‹_›
        have same : ∀ d' k', e.val = d'.length + 1 + k'.length → Splits d' k' (paths tracked) t.bytes.val →
            d = d' ∧ k = k' := fun d' k' he' h' => splits_unique hk h' (by omega)
        obtain ⟨b1, hopens, hb1⟩ := returns (opens_prefix_spec hroles hi (ht ▸ hk) hek)
        simp only [hopens, bind_ok]
        split
        · have hfirst := hb1.mp ‹_›
          obtain ⟨ms, hms, hmembers⟩ := returns (sharing_prefix_spec hroles hk hek)
          have hcount : ms.val.length = (prefixMembers d k (paths tracked)).length := by
            rw [← hmembers]; simp [bytesOf]
          simp only [hms, bind_ok]
          split
          · rename_i hover
            have hover' : 6 ≤ ms.val.length := by
              have : (5#usize : Std.Usize) < alloc.vec.Vec.len ms := by simpa [PREFIX_LIMIT] using hover
              scalar_tac
            obtain ⟨dir, hdirectory, hd⟩ := returns (directory_spec t (leaf_has_slash hleaf))
            obtain ⟨key, hprefix, hkey⟩ := returns (prefix_spec hk hek)
            obtain rfl : dir.val = d := directory_unique hd hdir
            obtain rfl := hkey
            obtain ⟨ws, hpush, hws⟩ := returns (alloc.vec.Vec.push_spec vs ⟨dir, some key, ms⟩ (by scalar_tac))
            simp only [hdirectory, hprefix, CohesionViolation.new, hpush, bind_ok]
            step as ⟨ n, hn ⟩
            refine ⟨by omega, by rw [hws]; simp; omega, ⟨ps ++ [⟨dir, some key, ms⟩], by rw [hws, hps]; simp,
              hinv.push (v := ⟨dir, some key, ms⟩) rfl hmembers (hcount ▸ hover') ?_ fun d' k' => ?_⟩, by omega⟩
            · rintro (⟨q, hq, h⟩ | ⟨h, _⟩)
              · exact hfirst q hq h
              · dsimp only at h
                omega
            · rw [or_assoc]
              refine or_congr_right ⟨fun ⟨h, h'⟩ => ?_, ?_⟩
              · by_cases hlt : d'.length + 1 + k'.length < e.val
                · exact .inl ⟨hlt, h'⟩
                · exact .inr (same d' k' (by omega) h')
              · rintro (⟨h, h'⟩ | ⟨rfl, rfl⟩)
                · exact ⟨by omega, h'⟩
                · exact ⟨by dsimp only; omega, hk⟩
          · rename_i hwithin
            step as ⟨ n, hn ⟩
            refine skip n hn fun d' k' he' h' h6 => absurd h6 ?_
            obtain ⟨rfl, rfl⟩ := same d' k' he' h'
            rw [← hcount]
            have : ¬ (5#usize : Std.Usize) < alloc.vec.Vec.len ms := by simpa [PREFIX_LIMIT] using hwithin
            scalar_tac
        · step as ⟨ n, hn ⟩
          refine skip n hn fun d' k' he' h' _ => ?_
          obtain ⟨rfl, rfl⟩ := same d' k' he' h'
          by_contra hnone
          exact ‹¬ _› (hb1.mpr fun q hq h => hnone ⟨q, hq, h⟩)
      · step as ⟨ n, hn ⟩
        exact skip n hn fun d' k' he' h' _ => by
          obtain rfl := directory_unique hdir h'.1.2
          exact absurd (hb.mpr ⟨k', he', h'⟩) ‹_›
    · simp only [WP.spec_ok]
      refine ⟨by omega, ps, hps, hinv.skip (fun d' k' h => (seen_succ hi).mpr (ht ▸ h.imp_right (·.2))) ?_⟩
      intro d' k' h _
      refine ((seen_succ hi).mp h).imp_right fun h' => ?_
      rw [← ht] at h'
      have := (splits_take h').1
      exact ⟨by scalar_tac, h'⟩
  · exact ⟨by simp, by simp, ps0, h0, by simpa using hfound⟩

theorem add_prefix_violations_spec {tracked : Slice TrackedPath} {roles : Slice Role}
    (hroles : Classifies tracked roles.val) (hfit : Fits (paths tracked)) (ds : alloc.vec.Vec CohesionViolation)
    (hlen : ds.val.length ≤ tracked.val.length) :
    add_prefix_violations ds tracked roles ⦃ vs => ∃ ps, vs.val = ds.val ++ ps ∧
      PrefixesFound (paths tracked) (SeenBefore (paths tracked) tracked.val.length) ps ⦄ := by
  have hsum : ds.val.length + ((paths tracked).map List.length).sum ≤ Std.Usize.max := by
    have split_sum : ∀ l : List Bytes, (l.map (·.length + 1)).sum = (l.map List.length).sum + l.length := fun l => by
      induction l <;> simp_all; omega
    have : (paths tracked).length = tracked.val.length := by simp [paths]
    rw [Fits, split_sum] at hfit
    omega
  unfold add_prefix_violations add_prefix_violations_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec CohesionViolation × Std.Usize) => tracked.length - s.2.val)
    (fun (s : alloc.vec.Vec CohesionViolation × Std.Usize) => s.2.val ≤ tracked.val.length ∧
      s.1.val.length + (((paths tracked).drop s.2.val).map List.length).sum ≤ Std.Usize.max ∧
      ∃ ps, s.1.val = ds.val ++ ps ∧ PrefixesFound (paths tracked) (SeenBefore (paths tracked) s.2.val) ps)
  · rintro ⟨vs, i⟩ ⟨hle, hroom, ps, hps, hinv⟩
    dsimp only at hle hroom hps hinv ⊢
    unfold add_prefix_violations_loop.body
    dsimp only
    split
    · have hi : i.val < tracked.val.length := by scalar_tac
      have hi' : i.val < roles.val.length := hroles.1 ▸ hi
      rw [List.drop_eq_getElem_cons (by simpa [paths] using hi)] at hroom
      simp only [List.map_cons, List.sum_cons, paths, List.getElem_map] at hroom
      step as ⟨ r, hr ⟩
      apply WP.spec_bind (is_leaf_spec r)
      intro b hb
      rw [hr, leaf_role_iff hroles hi hi'] at hb
      split
      · apply WP.spec_bind (add_violations_of_spec hroles hi (hb.mp ‹_›) hps hinv (by omega))
        rintro ws ⟨hwlen, qs, hqs, hfound⟩
        step as ⟨ n, hn ⟩
        exact ⟨by omega, by rw [hn]; simp only [paths]; omega, ⟨qs, hqs, hn ▸ hfound⟩, by scalar_tac⟩
      · step as ⟨ n, hn ⟩
        refine ⟨by omega, by rw [hn]; simp only [paths]; omega, ⟨ps, hps, hn ▸ hinv.skip ?_ ?_⟩, by scalar_tac⟩
        · exact fun d k h => (seen_succ hi).mpr (.inl h)
        · exact fun d k h _ => ((seen_succ hi).mp h).resolve_right fun h' => ‹¬ _› (hb.mpr h'.1.1)
    · simp only [WP.spec_ok]
      have : i.val = tracked.val.length := by scalar_tac
      exact ⟨ps, hps, this ▸ hinv⟩
  · refine ⟨by simp, by simpa using hsum, [], by simp, ?_, ?_, ?_⟩ <;> simp [SeenBefore]

/-- 違反の列が、上限を超えるディレクトリと接頭辞にちょうど一致する。 -/
structure Exact (all : List Bytes) (vs : List CohesionViolation) : Prop where
  leaves : ∀ v ∈ vs, prefixOf v = none → bytesOf v.members = directLeaves v.directory.val all
  directories : ∀ d, (∃ v ∈ vs, v.directory.val = d ∧ prefixOf v = none) ↔ 21 ≤ (directLeaves d all).length
  members : ∀ v ∈ vs, ∀ k, prefixOf v = some k → bytesOf v.members = prefixMembers v.directory.val k all
  prefixes : ∀ d k, (∃ v ∈ vs, v.directory.val = d ∧ prefixOf v = some k) ↔
    6 ≤ (prefixMembers d k all).length ∧ ∃ q ∈ all, Splits d k all q
  once : (vs.map fun v => (v.directory.val, prefixOf v)).Nodup

theorem exact_of_found {all : List Bytes} {n : Nat} {ds ps : List CohesionViolation} (hn : all.length ≤ n)
    (hd : FoundUpTo all n ds) (hp : PrefixesFound all (SeenBefore all n) ps) : Exact all (ds ++ ps) := by
  have no_key : ∀ v ∈ ps, prefixOf v ≠ none := fun v hv h => by obtain ⟨k, hk, _⟩ := hp.members v hv; simp [hk] at h
  have no_dir : ∀ v ∈ ds, ∀ k, prefixOf v ≠ some k := fun v hv k h => by simp [(hd.members v hv).2] at h
  refine ⟨fun v hv h => ?_, fun d => ?_, fun v hv k h => ?_, fun d k => ?_, ?_⟩
  · exact (hd.members v ((List.mem_append.mp hv).resolve_right (no_key v · h))).1
  · have : (∃ v ∈ ds ++ ps, v.directory.val = d ∧ prefixOf v = none) ↔ ∃ v ∈ ds, v.directory.val = d :=
      ⟨fun ⟨v, hv, h, h'⟩ => ⟨v, (List.mem_append.mp hv).resolve_right (no_key v · h'), h⟩,
        fun ⟨v, hv, h⟩ => ⟨v, List.mem_append_left _ hv, h, (hd.members v hv).2⟩⟩
    rw [this, hd.limit, List.take_of_length_le hn]
    refine and_iff_left_of_imp fun hmany => ?_
    obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos (by omega : 0 < (directLeaves d all).length)
    obtain ⟨hmem, h⟩ := List.mem_filter.mp hq
    exact ⟨q, hmem, of_decide_eq_true h⟩
  · obtain ⟨k', hk', hm⟩ := hp.members v ((List.mem_append.mp hv).resolve_left (no_dir v · k h))
    obtain rfl : k' = k := by simpa [hk'] using h
    exact hm
  · have := hp.limit d k
    rw [SeenBefore, List.take_of_length_le hn] at this
    rw [← this]
    exact ⟨fun ⟨v, hv, h, h'⟩ => ⟨v, (List.mem_append.mp hv).resolve_left (no_dir v · k h'), h, h'⟩,
      fun ⟨v, hv, h⟩ => ⟨v, List.mem_append_right _ hv, h⟩⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨List.Nodup.of_map Prod.fst (by simpa [Function.comp_def] using hd.once), hp.once, ?_⟩
    rintro a ha _ hb rfl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, hw, h⟩ := List.mem_map.mp hb
    exact no_key w hw ((congrArg Prod.snd h).trans (hd.members v hv).2)

/-- 判断の全体。前提 `Fits` のもとで、panic せずに終わる。`classify` が欠けを返せば同じ欠けを返し、返さなければ、
上限を超えるディレクトリと接頭辞にちょうど一致する違反の列を返す。

`Fits` は、全パスのバイト長に1ずつ足した総和が `Std.Usize.max` 以下であること。この総和は
`git ls-tree -rz --name-only` の出力の長さに当たる。接頭辞の違反の数は、パスの件数ではなくこの総和でしか
抑えられない。前提が無いと、違反の列への `Vec::push` があふれないことを示せない。

同じ入力で `Fits` と返り値がそろう例は、`twenty_leaves_pass`、`twenty_one_leaves_fail`、`five_files_pass`、
`parent_head_fails`、`leaf_head_fails`、`both_prefixes_fail` の6つ。 -/
theorem find_violations_spec (tracked : Slice TrackedPath) (hfit : Fits (paths tracked)) :
    find_violations tracked ⦃ result => match result with
      | .Ok vs => (∀ r, ¬ NoSource r (paths tracked)) ∧ (∃ roles, classify tracked = ok (.Ok roles)) ∧
          Exact (paths tracked) vs.val
      | .Err g => GapRule (paths tracked) g ∧ classify tracked = ok (.Err g) ⦄ := by
  obtain ⟨result, hok, hspec⟩ := returns (classify_spec tracked)
  unfold find_violations
  rw [hok]
  cases result with
  | Err g => simpa [WP.spec_ok] using hspec
  | Ok roles =>
    obtain ⟨hcomplete, hlen, hrules⟩ := hspec
    have hroles : Classifies tracked roles.val := ⟨hlen, fun i hi hi' =>
      hrules _ _ ⟨roles, i, rfl, by simp [paths, hi], List.getElem?_eq_getElem hi'⟩⟩
    obtain ⟨ds, hloop, hdlen, hd⟩ := returns (find_violations_loop_spec tracked roles hroles)
    obtain ⟨vs, hadd, ps, hvs, hp⟩ := returns (add_prefix_violations_spec (roles := alloc.vec.Vec.deref roles)
      (by simpa [alloc.vec.Vec.deref] using hroles) hfit ds hdlen)
    simp only [bind_ok, hloop, hadd, WP.spec_ok]
    exact ⟨hcomplete, ⟨roles, rfl⟩, hvs ▸ exact_of_found (by simp [paths]) hd hp⟩

/-- 公開の読み出しは、違反のディレクトリ、接頭辞、所属をそのまま返し、件数は所属の数を返す。 -/
theorem getters_spec (v : CohesionViolation) :
    (CohesionViolation.impl.directory v ⦃ d => d.val = v.directory.val ⦄) ∧
    (CohesionViolation.prefix v ⦃ k => k.map (·.val) = prefixOf v ⦄) ∧
    (CohesionViolation.impl.members v ⦃ ps => ps.val = v.members.val ⦄) ∧
    (v.count ⦃ n => n.val = v.members.val.length ⦄) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [CohesionViolation.impl.directory, WP.spec_ok, alloc.vec.Vec.deref]
  · unfold CohesionViolation.prefix prefixOf
    cases v.name_prefix <;> simp [WP.spec_ok, alloc.vec.Vec.deref]
  · simp [CohesionViolation.impl.members, WP.spec_ok, alloc.vec.Vec.deref]
  · simp [CohesionViolation.count, WP.spec_ok]

/-! ## Quint の不変条件に対応する定理 -/

/-- ディレクトリの違反の所属は、その直下の末端を、追跡しているパスの順に1回ずつ拾った列と一致する。子ディレクトリの
末端も、末端でないものも入らない。件数は所属の数と一致する。

Quint: `directLeavesExact` -/
theorem directLeavesExact (tracked : Slice TrackedPath) (hfit : Fits (paths tracked)) :
    find_violations tracked ⦃ result => ∀ vs, result = .Ok vs → ∀ v ∈ vs.val, prefixOf v = none →
      bytesOf v.members = directLeaves v.directory.val (paths tracked) ∧
      (∀ p ∈ bytesOf v.members, RoleRule p (paths tracked) .Leaf ∧ DirectlyIn v.directory.val p) ∧
      v.count ⦃ n => n.val = (directLeaves v.directory.val (paths tracked)).length ⦄ ⦄ := by
  apply WP.spec_mono (find_violations_spec tracked hfit)
  rintro _ h vs rfl v hv hnone
  have hmembers := h.2.2.leaves v hv hnone
  refine ⟨hmembers, fun p hp => ?_, ?_⟩
  · rw [hmembers] at hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  · apply WP.spec_mono (getters_spec v).2.2.2
    intro n hn
    rw [hn, ← hmembers]
    simp [bytesOf]

/-- ディレクトリの違反になるのは、直下の末端が21件以上のディレクトリの全部で、どれも1回だけ現れる。

Quint: `directoryLimitExact` -/
theorem directoryLimitExact (tracked : Slice TrackedPath) (hfit : Fits (paths tracked)) :
    find_violations tracked ⦃ result => ∀ vs, result = .Ok vs →
      (∀ d, (∃ v ∈ vs.val, v.directory.val = d ∧ prefixOf v = none) ↔
        21 ≤ (directLeaves d (paths tracked)).length) ∧
      (vs.val.map fun v => (v.directory.val, prefixOf v)).Nodup ⦄ := by
  apply WP.spec_mono (find_violations_spec tracked hfit)
  rintro _ h vs rfl
  exact ⟨h.2.2.directories, h.2.2.once⟩

/-- 接頭辞の違反の所属は、接頭辞の後に `_` と続きがある末端と、接頭辞そのものが名前の末端か親を、追跡しているパスの
順に1回ずつ拾った列と一致する。どちらも同じディレクトリの直下にある。件数は所属の数と一致する。

Quint: `prefixMembersExact` -/
theorem prefixMembersExact (tracked : Slice TrackedPath) (hfit : Fits (paths tracked)) :
    find_violations tracked ⦃ result => ∀ vs, result = .Ok vs → ∀ v ∈ vs.val, ∀ k, prefixOf v = some k →
      bytesOf v.members = prefixMembers v.directory.val k (paths tracked) ∧
      (∀ p ∈ bytesOf v.members,
        Splits v.directory.val k (paths tracked) p ∨ Heads v.directory.val k (paths tracked) p) ∧
      v.count ⦃ n => n.val = (prefixMembers v.directory.val k (paths tracked)).length ⦄ ⦄ := by
  apply WP.spec_mono (find_violations_spec tracked hfit)
  rintro _ h vs rfl v hv k hk
  have hmembers := h.2.2.members v hv k hk
  refine ⟨hmembers, fun p hp => ?_, ?_⟩
  · rw [hmembers] at hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  · apply WP.spec_mono (getters_spec v).2.2.2
    intro n hn
    rw [hn, ← hmembers]
    simp [bytesOf]

/-- 接頭辞そのものの名前のファイルは1件しかないので、同じパスが2度無ければ、6件の中に `_` で分けた末端がある。 -/
theorem six_files_include_a_tail {d k : Bytes} {all : List Bytes} (hnodup : all.Nodup)
    (h6 : 6 ≤ (prefixMembers d k all).length) : ∃ q ∈ all, Splits d k all q := by
  by_contra hnone
  have hsame : ∀ p ∈ prefixMembers d k all, p = d ++ 47#u8 :: (k ++ rsSuffix) := by
    intro p hp
    obtain ⟨hmem, h⟩ := List.mem_filter.mp hp
    obtain ⟨hr, hd, rfl⟩ := (of_decide_eq_true h).resolve_left fun h => hnone ⟨p, hmem, h⟩
    exact ((directly_in_iff_stem (hr.elim (·.1.2.1) (·.1.2.1))).mp hd).1
  have hone : (prefixMembers d k all).Nodup := hnodup.filter _
  rw [List.eq_replicate_of_mem hsame, List.nodup_replicate] at hone
  omega

/-- 接頭辞の違反になるのは、`_` で分けた末端があり、共有するファイルが6件以上の接頭辞の全部で、どれも1回だけ現れる。
同じパスが2度無ければ、件数だけで決まる。

Quint: `prefixLimitExact` -/
theorem prefixLimitExact (tracked : Slice TrackedPath) (hfit : Fits (paths tracked)) :
    find_violations tracked ⦃ result => ∀ vs, result = .Ok vs →
      (∀ d k, (∃ v ∈ vs.val, v.directory.val = d ∧ prefixOf v = some k) ↔
        6 ≤ (prefixMembers d k (paths tracked)).length ∧ ∃ q ∈ paths tracked, Splits d k (paths tracked) q) ∧
      ((paths tracked).Nodup → ∀ d k, (∃ v ∈ vs.val, v.directory.val = d ∧ prefixOf v = some k) ↔
        6 ≤ (prefixMembers d k (paths tracked)).length) ∧
      (vs.val.map fun v => (v.directory.val, prefixOf v)).Nodup ⦄ := by
  apply WP.spec_mono (find_violations_spec tracked hfit)
  rintro _ h vs rfl
  exact ⟨h.2.2.prefixes, fun hnodup d k => (h.2.2.prefixes d k).trans
    (and_iff_left_of_imp (six_files_include_a_tail hnodup)), h.2.2.once⟩

/-! ## 前提と結果がそろう例

1つの実際の入力で、前提と `find_violations` の返す値が同時に成り立つことを示す。
-/

/-- crates/a/src -/
def source : Bytes := shallow.take 12

/-- crates/a/src の直下の、1文字の名前の末端。 -/
def leaves (names : List Std.U8) : List Bytes := names.map fun c => shallow ++ [c] ++ rsSuffix

/-- b から u までの20文字。 -/
def twenty : List Std.U8 := [98#u8, 99#u8, 100#u8, 101#u8, 102#u8, 103#u8, 104#u8, 105#u8, 106#u8, 107#u8, 108#u8,
  109#u8, 110#u8, 111#u8, 112#u8, 113#u8, 114#u8, 115#u8, 116#u8, 117#u8]

/-- 3つのルートがそろい、`source` の直下に `names` の末端、その子ディレクトリ `foo` に末端が1つある一覧。 -/
def nested (names : List Std.U8) : List Bytes :=
  [cratesLib, toolsLib, xtaskMain] ++ leaves names ++ [shallow ++ foo ++ child]

/-- `nested` の末端があるディレクトリは、`source` とその子の `foo` だけ。 -/
theorem nested_directories {names : List Std.U8}
    (h : ∀ p ∈ nested names, RoleRule p (nested names) .Leaf → DirectlyIn source p ∨ DirectlyIn (shallow ++ foo) p)
    {d : Bytes} (hd : 0 < (directLeaves d (nested names)).length) : d = source ∨ d = shallow ++ foo := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos hd
  obtain ⟨hmem, hleaf⟩ := List.mem_filter.mp hp
  have hleaf := of_decide_eq_true hleaf
  exact (h p hmem hleaf.1).imp (directory_unique hleaf.2) (directory_unique hleaf.2)

/-- 短いパスの短い一覧は、`usize` に収まる。 -/
theorem short_fits {all : List Bytes} (hlen : all.length ≤ 100) (h : ∀ p ∈ all, p.length ≤ 100) : Fits all := by
  have hsum := List.sum_le_length_nsmul (all.map (·.length + 1)) 101
    (by simpa using fun p hp => Nat.lt_succ_of_le (h p hp))
  rw [List.length_map, smul_eq_mul] at hsum
  unfold Fits
  scalar_tac

/-- `_` がどのパスにも無ければ、接頭辞の違反は無い。 -/
theorem no_prefix {all : List Bytes} {vs : List CohesionViolation} (h : Exact all vs) (hno : ∀ p ∈ all, 95#u8 ∉ p) :
    ∀ v ∈ vs, prefixOf v = none := by
  intro v hv
  by_contra hk
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hk
  obtain ⟨_, q, hq, hs⟩ := (h.prefixes _ _).mp ⟨v, hv, rfl, hk⟩
  obtain ⟨_, _, _, hp⟩ := splits_shape hs
  exact hno q hq (by rw [hp]; simp)

/-- 直下に20件、子ディレクトリに1件の末端がある入力では、合わせて21件でも違反は無い。 -/
theorem twenty_leaves_pass : ∃ (tracked : Slice TrackedPath) (vs : alloc.vec.Vec CohesionViolation),
    paths tracked = nested twenty ∧ Fits (paths tracked) ∧
    (directLeaves source (paths tracked)).length = 20 ∧
    (directLeaves (shallow ++ foo) (paths tracked)).length = 1 ∧
    find_violations tracked = ok (.Ok vs) ∧ vs.val = [] := by
  have hsource : (directLeaves source (nested twenty)).length = 20 := by decide +kernel
  have hfoo : (directLeaves (shallow ++ foo) (nested twenty)).length = 1 := by decide +kernel
  obtain ⟨tracked, h⟩ := is_an_input (all := nested twenty) (by decide) (by decide)
  have hfit : Fits (paths tracked) := h ▸ short_fits (by decide) (by decide)
  obtain ⟨result, hok, hspec⟩ := returns (find_violations_spec tracked hfit)
  rw [h] at hspec
  cases result with
  | Err g => exact absurd hspec.1 (by cases g with | _ r => cases r <;> unfold GapRule <;> decide)
  | Ok vs =>
    refine ⟨tracked, vs, h, hfit, h ▸ hsource, h ▸ hfoo, hok, List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_⟩
    have hmany := (hspec.2.2.directories _).mp ⟨v, hv, rfl, no_prefix hspec.2.2 (by decide) v hv⟩
    rcases nested_directories (names := twenty) (by decide +kernel)
        (Nat.lt_of_lt_of_le (by decide) hmany) with hd | hd <;>
      rw [hd] at hmany <;> omega

/-- 直下に21件の末端がある入力では、そのディレクトリの違反を1件だけ返す。所属は21件の末端で、件数は21になる。 -/
theorem twenty_one_leaves_fail : ∃ (tracked : Slice TrackedPath) (vs : alloc.vec.Vec CohesionViolation)
    (v : CohesionViolation), paths tracked = nested (97#u8 :: twenty) ∧ Fits (paths tracked) ∧
    (directLeaves source (paths tracked)).length = 21 ∧ find_violations tracked = ok (.Ok vs) ∧ vs.val = [v] ∧
    v.directory.val = source ∧ bytesOf v.members = leaves (97#u8 :: twenty) ∧ v.count = ok 21#usize := by
  have hsource : directLeaves source (nested (97#u8 :: twenty)) = leaves (97#u8 :: twenty) := by decide +kernel
  have hfoo : (directLeaves (shallow ++ foo) (nested (97#u8 :: twenty))).length = 1 := by decide +kernel
  obtain ⟨tracked, h⟩ := is_an_input (all := nested (97#u8 :: twenty)) (by decide) (by decide)
  have hfit : Fits (paths tracked) := h ▸ short_fits (by decide) (by decide)
  obtain ⟨result, hok, hspec⟩ := returns (find_violations_spec tracked hfit)
  rw [h] at hspec
  cases result with
  | Err g => exact absurd hspec.1 (by cases g with | _ r => cases r <;> unfold GapRule <;> decide)
  | Ok vs =>
    have hnone := no_prefix hspec.2.2 (by decide)
    obtain ⟨hmembers, hlimit, _, _, honce⟩ := hspec.2.2
    have single : ∀ v ∈ vs.val, v.directory.val = source := by
      intro v hv
      have hmany := (hlimit _).mp ⟨v, hv, rfl, hnone v hv⟩
      rcases nested_directories (names := 97#u8 :: twenty) (by decide +kernel)
        (Nat.lt_of_lt_of_le (by decide) hmany) with hd | hd
      · exact hd
      · rw [hd] at hmany
        omega
    obtain ⟨v, hv, hdir, _⟩ := (hlimit source).mpr (by rw [hsource]; decide)
    have hone : vs.val = [v] := by
      cases hvs : vs.val with
      | nil => simp [hvs] at hv
      | cons a rest =>
        cases rest with
        | nil => simp_all
        | cons b rest =>
          have ha := single a (by simp [hvs])
          have hb := single b (by simp [hvs])
          simp [hvs, ha, hb, hnone a (by simp [hvs]), hnone b (by simp [hvs])] at honce
    have hleaves : bytesOf v.members = leaves (97#u8 :: twenty) := by rw [hmembers v hv (hnone v hv), hdir, hsource]
    obtain ⟨n, hn, hcount⟩ := returns (getters_spec v).2.2.2
    have hlen : v.members.val.length = 21 := by simpa [bytesOf, leaves, twenty] using congrArg List.length hleaves
    refine ⟨tracked, vs, v, h, hfit, by rw [h, hsource]; decide, hok, hone, hdir, hleaves, ?_⟩
    rw [hn]
    congr 1
    scalar_tac

/-- `tools` だけにパスが無い入力では、`classify` の返す欠けを、そのまま返す。 -/
theorem gap_is_returned : ∃ tracked : Slice TrackedPath, paths tracked = [cratesLib, xtaskMain] ∧
    MissingRoot .Tools (paths tracked) ∧ classify tracked = ok (.Err (.MissingRoot .Tools)) ∧
    find_violations tracked = ok (.Err (.MissingRoot .Tools)) := by
  obtain ⟨tracked, h, _, _, _, hmissing, hgap⟩ := missing_root_is_returned
  exact ⟨tracked, h, hmissing, hgap, by simp [find_violations, hgap]⟩

/-- パス `p` から作れる、ディレクトリと接頭辞の組。 -/
def candidates (p : Bytes) : List (Bytes × Bytes) :=
  (p.inits.filter fun d => DirectlyIn d p).flatMap fun d => (stem d p).inits.map (d, ·)

/-- 20件までの短い一覧では、上限を超える接頭辞 `over` のとおりに違反を返す。 -/
theorem reports {all : List Bytes} {over : List (Bytes × Bytes)} (hlen : all.length ≤ 20)
    (hshort : ∀ p ∈ all, p.length ≤ 100) (hroots : ∀ r, ¬ NoSource r all) (honce : over.Nodup)
    (hall : ∀ g ∈ all.flatMap candidates, 6 ≤ (prefixMembers g.1 g.2 all).length → g ∈ over)
    (hover : ∀ g ∈ over, 6 ≤ (prefixMembers g.1 g.2 all).length ∧ ∃ q ∈ all, Splits g.1 g.2 all q) :
    ∃ (tracked : Slice TrackedPath) (vs : alloc.vec.Vec CohesionViolation), paths tracked = all ∧
      Fits (paths tracked) ∧ find_violations tracked = ok (.Ok vs) ∧
      (vs.val.map fun v => (v.directory.val, prefixOf v)).Perm (over.map fun g => (g.1, some g.2)) ∧
      ∀ v ∈ vs.val, ∀ k, prefixOf v = some k → bytesOf v.members = prefixMembers v.directory.val k all ∧
        v.count ⦃ n => n.val = (prefixMembers v.directory.val k all).length ⦄ := by
  obtain ⟨tracked, h⟩ := is_an_input (all := all) (by omega) hshort
  have hfit : Fits (paths tracked) := h ▸ short_fits (by omega) hshort
  obtain ⟨result, hok, hspec, hcount⟩ :=
    returns (WP.spec_and (find_violations_spec tracked hfit) (prefixMembersExact tracked hfit))
  rw [h] at hspec hcount
  cases result with
  | Err g =>
    obtain r | r := g
    · exact absurd (fun ⟨p, hp, hu, _⟩ => hspec.1 ⟨p, hp, hu⟩) (hroots r)
    · exact absurd hspec.1.2 (hroots r)
  | Ok vs =>
    have hexact := hspec.2.2
    refine ⟨tracked, vs, h, hfit, hok, (List.perm_ext_iff_of_nodup hexact.once (honce.map fun a b => ?_)).mpr fun g => ?_,
      fun v hv k hk => ⟨hexact.members v hv k hk, (hcount vs rfl v hv k hk).2.2⟩⟩
    · rintro hab
      simpa [Prod.ext_iff] using hab
    · obtain ⟨d, _ | k⟩ := g
      · simp only [List.mem_map, Prod.mk.injEq, hexact.directories, reduceCtorEq, and_false, exists_false, iff_false]
        have := List.length_filter_le (fun p => decide (DirectLeaf d all p)) all
        unfold directLeaves
        omega
      · simp only [List.mem_map, Prod.mk.injEq, hexact.prefixes, Option.some.injEq]
        constructor
        · rintro ⟨h6, q, hq, hs⟩
          refine ⟨(d, k), hall (d, k) (List.mem_flatMap.mpr ⟨q, hq, List.mem_flatMap.mpr ⟨d, ?_, ?_⟩⟩) h6, rfl, rfl⟩
          · exact List.mem_filter.mpr
              ⟨(List.mem_inits _ _).mpr ((List.prefix_append _ _).trans hs.1.2.1), by simpa using hs.1.2⟩
          · exact List.mem_map.mpr ⟨k, (List.mem_inits _ _).mpr ((List.prefix_append _ _).trans hs.2.2.1), rfl⟩
        · rintro ⟨g, hg, rfl, rfl⟩
          exact hover g hg

/-- 3つのルートがそろい、`source` の直下に `stem` と `_` と1文字の名前の末端が `names` の数だけある一覧。 -/
def tailed (stem names : Bytes) : List Bytes :=
  [cratesLib, toolsLib, xtaskMain] ++ names.map fun c => shallow ++ stem ++ [95#u8, c] ++ rsSuffix

/-- crates/a/src/foo.rs -/
def fooFile : Bytes := shallow ++ foo ++ rsSuffix

/-- crates/a/src/foo/README.md -/
def readme : Bytes :=
  shallow ++ foo ++ [47#u8, 82#u8, 69#u8, 65#u8, 68#u8, 77#u8, 69#u8, 46#u8, 109#u8, 100#u8]

/-- foo_bar -/
def fooBar : Bytes := foo ++ [95#u8] ++ bar

/-- `foo` を共有するファイルが5件の入力では、違反は無い。4件の末端と末端の `foo.rs`、5件の末端と `foobar.rs` の2つ。 -/
theorem five_files_pass : ∀ all ∈ [tailed foo (twenty.take 4) ++ [fooFile],
      tailed foo (twenty.take 5) ++ [shallow ++ foo ++ bar ++ rsSuffix]],
    (prefixMembers source foo all).length = 5 ∧ ∃ (tracked : Slice TrackedPath) (vs : alloc.vec.Vec CohesionViolation),
      paths tracked = all ∧ Fits (paths tracked) ∧ find_violations tracked = ok (.Ok vs) ∧ vs.val = [] := by
  intro all hall
  obtain ⟨hlen, hshort, hroots, hcount, hwithin⟩ := (by decide +kernel : ∀ all ∈ [_, _],
    all.length ≤ 20 ∧ (∀ p ∈ all, p.length ≤ 100) ∧ (∀ r ∈ [.Crates, .Tools, .Xtask], ¬ NoSource r all) ∧
    (prefixMembers source foo all).length = 5 ∧
    ∀ g ∈ all.flatMap candidates, 6 ≤ (prefixMembers g.1 g.2 all).length → g ∈ []) all hall
  obtain ⟨tracked, vs, h, hfit, hok, hperm, _⟩ :=
    reports (over := []) hlen hshort (fun r => hroots r (by cases r <;> simp)) (by simp) hwithin (by simp)
  exact ⟨hcount, tracked, vs, h, hfit, hok, by simpa using hperm⟩

/-- 共有するファイルが6件の接頭辞が1つの入力では、その違反を1件だけ返し、件数は6になる。 -/
theorem one_prefix_fails {all : List Bytes} {d k : Bytes} (hlen : all.length ≤ 20) (hshort : ∀ p ∈ all, p.length ≤ 100)
    (hroots : ∀ r, ¬ NoSource r all)
    (hall : ∀ g ∈ all.flatMap candidates, 6 ≤ (prefixMembers g.1 g.2 all).length → g ∈ [(d, k)])
    (h6 : (prefixMembers d k all).length = 6) (hsplits : ∃ q ∈ all, Splits d k all q) :
    ∃ (tracked : Slice TrackedPath) (vs : alloc.vec.Vec CohesionViolation) (v : CohesionViolation),
      paths tracked = all ∧ Fits (paths tracked) ∧ find_violations tracked = ok (.Ok vs) ∧ vs.val = [v] ∧
      v.directory.val = d ∧ prefixOf v = some k ∧ bytesOf v.members = prefixMembers d k all ∧ v.count = ok 6#usize := by
  obtain ⟨tracked, vs, h, hfit, hok, hperm, hmembers⟩ := reports hlen hshort hroots (by simp) hall
    (by simpa using ⟨by omega, hsplits⟩)
  obtain ⟨v, hv, hplace⟩ := List.map_eq_singleton_iff.mp (List.perm_singleton.mp hperm)
  simp only [Prod.mk.injEq] at hplace
  obtain ⟨hm, hcount⟩ := hmembers v (by simp [hv]) k hplace.2
  rw [hplace.1] at hm hcount
  obtain ⟨n, hn, hnval⟩ := returns hcount
  refine ⟨tracked, vs, v, h, hfit, hok, hv, hplace.1, hplace.2, hm, ?_⟩
  rw [hn]
  congr 1
  scalar_tac

/-- 5件の末端と、親の `foo.rs` がある入力では、`foo` の違反を1件だけ返す。直下の末端は5件のままである。 -/
theorem parent_head_fails : ∃ (tracked : Slice TrackedPath) (vs : alloc.vec.Vec CohesionViolation)
    (v : CohesionViolation), paths tracked = tailed foo (twenty.take 5) ++ [fooFile, readme] ∧
    Fits (paths tracked) ∧ RoleRule fooFile (paths tracked) .Parent ∧ (directLeaves source (paths tracked)).length = 5 ∧
    find_violations tracked = ok (.Ok vs) ∧ vs.val = [v] ∧ v.directory.val = source ∧ prefixOf v = some foo ∧
    bytesOf v.members = (tailed foo (twenty.take 5)).drop 3 ++ [fooFile] ∧ v.count = ok 6#usize := by
  obtain ⟨tracked, vs, v, h, hfit, hok, hv, hd, hk, hm, hn⟩ := one_prefix_fails (d := source) (k := foo)
    (all := tailed foo (twenty.take 5) ++ [fooFile, readme]) (by decide) (by decide)
    (by intro r; cases r <;> decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨tracked, vs, v, h, hfit, by rw [h]; decide +kernel, by rw [h]; decide +kernel, hok, hv, hd, hk,
    hm.trans (by decide +kernel), hn⟩

/-- 5件の末端と、末端の `foo.rs` がある入力では、`foo` の違反を1件だけ返す。`foo.rs` は1回だけ数える。 -/
theorem leaf_head_fails : ∃ (tracked : Slice TrackedPath) (vs : alloc.vec.Vec CohesionViolation)
    (v : CohesionViolation), paths tracked = tailed foo (twenty.take 5) ++ [fooFile] ∧
    Fits (paths tracked) ∧ RoleRule fooFile (paths tracked) .Leaf ∧ find_violations tracked = ok (.Ok vs) ∧ vs.val = [v] ∧
    v.directory.val = source ∧ prefixOf v = some foo ∧
    bytesOf v.members = (tailed foo (twenty.take 5)).drop 3 ++ [fooFile] ∧ v.count = ok 6#usize := by
  obtain ⟨tracked, vs, v, h, hfit, hok, hv, hd, hk, hm, hn⟩ := one_prefix_fails (d := source) (k := foo)
    (all := tailed foo (twenty.take 5) ++ [fooFile]) (by decide) (by decide)
    (by intro r; cases r <;> decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨tracked, vs, v, h, hfit, by rw [h]; decide +kernel, hok, hv, hd, hk, hm.trans (by decide +kernel), hn⟩

/-- `foo_bar_b.rs` などの5件と `foo_bar.rs` がある入力では、同じ6件が `foo` と `foo_bar` の両方の違反になる。 -/
theorem both_prefixes_fail : ∃ (tracked : Slice TrackedPath) (vs : alloc.vec.Vec CohesionViolation),
    paths tracked = tailed fooBar (twenty.take 5) ++ [shallow ++ fooBar ++ rsSuffix] ∧ Fits (paths tracked) ∧
    find_violations tracked = ok (.Ok vs) ∧
    (vs.val.map fun v => (v.directory.val, prefixOf v)).Perm [(source, some foo), (source, some fooBar)] ∧
    ∀ v ∈ vs.val, bytesOf v.members = (paths tracked).drop 3 := by
  obtain ⟨tracked, vs, h, hfit, hok, hperm, hmembers⟩ := reports (over := [(source, foo), (source, fooBar)])
    (all := tailed fooBar (twenty.take 5) ++ [shallow ++ fooBar ++ rsSuffix]) (by decide) (by decide)
    (by intro r; cases r <;> decide) (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨tracked, vs, h, hfit, hok, hperm, fun v hv => ?_⟩
  have hplace := hperm.mem_iff.mp (List.mem_map_of_mem hv)
  simp only [List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hplace
  rcases hplace with ⟨hd, hk⟩ | ⟨hd, hk⟩ <;> rw [(hmembers v hv _ hk).1, hd, h] <;> decide +kernel

end fraktory_tool_decision.PackageCohesionLimits
