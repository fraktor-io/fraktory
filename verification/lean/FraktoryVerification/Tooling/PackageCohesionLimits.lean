import FraktoryVerification.Tooling.PackageCohesion
open Aeneas Aeneas.Std Result

/-!
# `package_cohesion::find_violations` の証明

末端を20件より多く直下に置くディレクトリを挙げる判断（#285）の証明。

翻訳元の Quint のモデルは `models/tooling/package_cohesion_limits.qnt` で、定理の名前はその不変条件の名前に合わせる。
末端の規則（`RoleRule`）は `PackageCohesion.lean` のものを使い、直下の末端（`directLeaves`）は Rust の関数を
参照せずにここに直接書く。件数は上限の20ではなく、違反になる最小の21で書く。
-/

namespace fraktory_tool_decision.PackageCohesionLimits

open PackageCohesion package_cohesion.classify package_cohesion.cohesion_violation package_cohesion.find_violations
  package_cohesion.inventory_gap package_cohesion.role package_cohesion.source_root package_cohesion.tracked_path

/-- `p` は、ディレクトリ `d` の直下にある。`d` と、その後の `/` の先に、`/` は無い。 -/
def DirectlyIn (d p : Bytes) : Prop := d ++ [47#u8] <+: p ∧ 47#u8 ∉ p.drop (d.length + 1)

/-- `p` は、ディレクトリ `d` の直下の末端。 -/
def DirectLeaf (d : Bytes) (all : List Bytes) (p : Bytes) : Prop := RoleRule p all .Leaf ∧ DirectlyIn d p

instance (d p : Bytes) : Decidable (DirectlyIn d p) := by unfold DirectlyIn; infer_instance
instance (d : Bytes) (all : List Bytes) (p : Bytes) : Decidable (DirectLeaf d all p) := by
  unfold DirectLeaf; infer_instance

/-- ディレクトリ `d` の直下の末端を、追跡しているパスの順に1回ずつ拾った列。 -/
def directLeaves (d : Bytes) (all : List Bytes) : List Bytes := all.filter fun p => DirectLeaf d all p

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

/-! ## 関数ごとの仕様 -/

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
    apply WP.spec_mono (Gate.holds_range_at_exact_spec path 0#usize o 0#usize m)
    intro b hb
    rw [hb, hnm']
    unfold Gate.HoldsRangeAt
    constructor
    · rintro ⟨_, _, _, hall⟩
      apply List.ext_getElem (by simp; omega)
      intro k hk hk'
      simp only [List.length_take] at hk hk'
      simpa using hall k (by simp; omega) (by simp; omega) (by simp; omega)
    · intro he
      refine ⟨by simp, hm, by simp; omega, fun k ht hp hk => ?_⟩
      have hkm : k < m.val := by simpa using hk
      have := List.getElem_of_eq he (i := k) (by simp; omega)
      simpa using this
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

theorem is_leaf_spec (r : Role) : is_leaf r ⦃ b => b = true ↔ r = .Leaf ⦄ := by
  cases r <;> simp [is_leaf, WP.spec_ok]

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

/-- 位置 `n` の手前まで見たときに、違反の列が満たすこと。 -/
structure FoundUpTo (all : List Bytes) (n : Nat) (vs : List CohesionViolation) : Prop where
  members : ∀ v ∈ vs, bytesOf v.members = directLeaves v.directory.val all
  limit : ∀ d, (∃ v ∈ vs, v.directory.val = d) ↔
    21 ≤ (directLeaves d all).length ∧ ∃ q ∈ all.take n, DirectLeaf d all q
  once : (vs.map (·.directory.val)).Nodup

theorem find_violations_loop_spec (tracked : Slice TrackedPath) (roles : alloc.vec.Vec Role)
    (hroles : Classifies tracked roles.val) :
    find_violations_loop tracked roles (alloc.vec.Vec.new CohesionViolation) 0#usize ⦃ vs =>
      FoundUpTo (paths tracked) tracked.val.length vs.val ⦄ := by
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
          obtain ⟨ws, hpush, hws⟩ := returns (alloc.vec.Vec.push_spec vs ⟨dir, ps⟩ (by scalar_tac))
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
              exact hdir' ▸ hps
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
              · exact ⟨⟨dir, ps⟩, List.mem_append_right _ (by simp),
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
      exact this ▸ ⟨hmembers, hlimit, honce⟩
  · refine ⟨by simp, by simp, ?_, ?_, ?_⟩ <;> simp

/-- 違反の列が、上限を超えるディレクトリとちょうど一致する。 -/
structure Exact (all : List Bytes) (vs : List CohesionViolation) : Prop where
  members : ∀ v ∈ vs, bytesOf v.members = directLeaves v.directory.val all
  limit : ∀ d, (∃ v ∈ vs, v.directory.val = d) ↔ 21 ≤ (directLeaves d all).length
  once : (vs.map (·.directory.val)).Nodup

/-- 判断の全体。どのパスの並びでも panic せずに終わる。`classify` が欠けを返せば同じ欠けを返し、返さなければ、
上限を超えるディレクトリとちょうど一致する違反の列を返す。 -/
theorem find_violations_spec (tracked : Slice TrackedPath) :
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
    obtain ⟨vs, hloop, hmembers, hlimit, honce⟩ := returns (find_violations_loop_spec tracked roles hroles)
    simp only [bind_ok, hloop, WP.spec_ok]
    refine ⟨hcomplete, ⟨roles, rfl⟩, hmembers, fun d => ?_, honce⟩
    rw [hlimit, List.take_of_length_le (by simp [paths])]
    refine and_iff_left_of_imp fun hmany => ?_
    obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos (by omega : 0 < (directLeaves d (paths tracked)).length)
    obtain ⟨hmem, h⟩ := List.mem_filter.mp hq
    exact ⟨q, hmem, of_decide_eq_true h⟩

/-- 公開の読み出しは、違反のディレクトリと所属をそのまま返し、件数は所属の数を返す。 -/
theorem getters_spec (v : CohesionViolation) :
    (CohesionViolation.impl.directory v ⦃ d => d.val = v.directory.val ⦄) ∧
    (CohesionViolation.impl.members v ⦃ ps => ps.val = v.members.val ⦄) ∧
    (v.count ⦃ n => n.val = v.members.val.length ⦄) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [CohesionViolation.impl.directory, WP.spec_ok, alloc.vec.Vec.deref]
  · simp [CohesionViolation.impl.members, WP.spec_ok, alloc.vec.Vec.deref]
  · simp [CohesionViolation.count, WP.spec_ok]

/-! ## Quint の不変条件に対応する定理 -/

/-- 違反の所属は、そのディレクトリの直下の末端を、追跡しているパスの順に1回ずつ拾った列と一致する。子ディレクトリの
末端も、末端でないものも入らない。件数は所属の数と一致する。

Quint: `directLeavesExact` -/
theorem directLeavesExact (tracked : Slice TrackedPath) :
    find_violations tracked ⦃ result => ∀ vs, result = .Ok vs → ∀ v ∈ vs.val,
      bytesOf v.members = directLeaves v.directory.val (paths tracked) ∧
      (∀ p ∈ bytesOf v.members, RoleRule p (paths tracked) .Leaf ∧ DirectlyIn v.directory.val p) ∧
      v.count ⦃ n => n.val = (directLeaves v.directory.val (paths tracked)).length ⦄ ⦄ := by
  apply WP.spec_mono (find_violations_spec tracked)
  rintro _ h vs rfl v hv
  have hmembers := h.2.2.members v hv
  refine ⟨hmembers, fun p hp => ?_, ?_⟩
  · rw [hmembers] at hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  · apply WP.spec_mono (getters_spec v).2.2
    intro n hn
    rw [hn, ← hmembers]
    simp [bytesOf]

/-- 違反になるのは、直下の末端が21件以上のディレクトリの全部で、どれも1回だけ現れる。

Quint: `directoryLimitExact` -/
theorem directoryLimitExact (tracked : Slice TrackedPath) :
    find_violations tracked ⦃ result => ∀ vs, result = .Ok vs →
      (∀ d, (∃ v ∈ vs.val, v.directory.val = d) ↔ 21 ≤ (directLeaves d (paths tracked)).length) ∧
      (vs.val.map (·.directory.val)).Nodup ⦄ := by
  apply WP.spec_mono (find_violations_spec tracked)
  rintro _ h vs rfl
  exact ⟨h.2.2.limit, h.2.2.once⟩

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

/-- 直下に20件、子ディレクトリに1件の末端がある入力では、合わせて21件でも違反は無い。 -/
theorem twenty_leaves_pass : ∃ (tracked : Slice TrackedPath) (vs : alloc.vec.Vec CohesionViolation),
    paths tracked = nested twenty ∧ (directLeaves source (paths tracked)).length = 20 ∧
    (directLeaves (shallow ++ foo) (paths tracked)).length = 1 ∧
    find_violations tracked = ok (.Ok vs) ∧ vs.val = [] := by
  have hsource : (directLeaves source (nested twenty)).length = 20 := by decide +kernel
  have hfoo : (directLeaves (shallow ++ foo) (nested twenty)).length = 1 := by decide +kernel
  obtain ⟨tracked, h⟩ := is_an_input (all := nested twenty) (by decide) (by decide)
  obtain ⟨result, hok, hspec⟩ := returns (find_violations_spec tracked)
  rw [h] at hspec
  cases result with
  | Err g => exact absurd hspec.1 (by cases g with | _ r => cases r <;> unfold GapRule <;> decide)
  | Ok vs =>
    refine ⟨tracked, vs, h, h ▸ hsource, h ▸ hfoo, hok, List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_⟩
    have hmany := (hspec.2.2.limit _).mp ⟨v, hv, rfl⟩
    rcases nested_directories (names := twenty) (by decide +kernel)
        (Nat.lt_of_lt_of_le (by decide) hmany) with hd | hd <;>
      rw [hd] at hmany <;> omega

/-- 直下に21件の末端がある入力では、そのディレクトリの違反を1件だけ返す。所属は21件の末端で、件数は21になる。 -/
theorem twenty_one_leaves_fail : ∃ (tracked : Slice TrackedPath) (vs : alloc.vec.Vec CohesionViolation)
    (v : CohesionViolation), paths tracked = nested (97#u8 :: twenty) ∧
    (directLeaves source (paths tracked)).length = 21 ∧ find_violations tracked = ok (.Ok vs) ∧ vs.val = [v] ∧
    v.directory.val = source ∧ bytesOf v.members = leaves (97#u8 :: twenty) ∧ v.count = ok 21#usize := by
  have hsource : directLeaves source (nested (97#u8 :: twenty)) = leaves (97#u8 :: twenty) := by decide +kernel
  have hfoo : (directLeaves (shallow ++ foo) (nested (97#u8 :: twenty))).length = 1 := by decide +kernel
  obtain ⟨tracked, h⟩ := is_an_input (all := nested (97#u8 :: twenty)) (by decide) (by decide)
  obtain ⟨result, hok, hspec⟩ := returns (find_violations_spec tracked)
  rw [h] at hspec
  cases result with
  | Err g => exact absurd hspec.1 (by cases g with | _ r => cases r <;> unfold GapRule <;> decide)
  | Ok vs =>
    obtain ⟨hmembers, hlimit, honce⟩ := hspec.2.2
    have single : ∀ v ∈ vs.val, v.directory.val = source := by
      intro v hv
      have hmany := (hlimit _).mp ⟨v, hv, rfl⟩
      rcases nested_directories (names := 97#u8 :: twenty) (by decide +kernel)
        (Nat.lt_of_lt_of_le (by decide) hmany) with hd | hd
      · exact hd
      · rw [hd] at hmany
        omega
    obtain ⟨v, hv, hdir⟩ := (hlimit source).mpr (by rw [hsource]; decide)
    have hone : vs.val = [v] := by
      cases hvs : vs.val with
      | nil => simp [hvs] at hv
      | cons a rest =>
        cases rest with
        | nil => simp_all
        | cons b rest =>
          have ha := single a (by simp [hvs])
          have hb := single b (by simp [hvs])
          simp [hvs, ha, hb] at honce
    have hleaves : bytesOf v.members = leaves (97#u8 :: twenty) := by rw [hmembers v hv, hdir, hsource]
    obtain ⟨n, hn, hcount⟩ := returns (getters_spec v).2.2
    have hlen : v.members.val.length = 21 := by simpa [bytesOf, leaves, twenty] using congrArg List.length hleaves
    refine ⟨tracked, vs, v, h, by rw [h, hsource]; decide, hok, hone, hdir, hleaves, ?_⟩
    rw [hn]
    congr 1
    scalar_tac

/-- `tools` だけにパスが無い入力では、`classify` の返す欠けを、そのまま返す。 -/
theorem gap_is_returned : ∃ tracked : Slice TrackedPath, paths tracked = [cratesLib, xtaskMain] ∧
    MissingRoot .Tools (paths tracked) ∧ classify tracked = ok (.Err (.MissingRoot .Tools)) ∧
    find_violations tracked = ok (.Err (.MissingRoot .Tools)) := by
  obtain ⟨tracked, h, _, _, _, hmissing, hgap⟩ := missing_root_is_returned
  exact ⟨tracked, h, hmissing, hgap, by simp [find_violations, hgap]⟩

end fraktory_tool_decision.PackageCohesionLimits
