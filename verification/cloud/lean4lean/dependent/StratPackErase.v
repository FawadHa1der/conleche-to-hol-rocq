(** The packed table keeps a single representative per semantic class.
    To verify a packed conversion we place the full occurrence table at
    the oldest end. It is invisible to every source occurrence. This is
    a second application of inverse weakening, after the one removing
    instances internal to a derivation. *)
From Joint Require Export StratPack.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma oldest_context {E U G D} :
  VEnvWF E -> VCtxWF E U G -> VCtxWF E U D -> VCtxWF E U (G ++ D).
Proof.
  intros wf. induction G as [|A G ih]; intros wg wd; [exact wd|].
  pose proof (VCtxWF_closed (VEnvWF_closed wf) wg) as [cg ca].
  destruct wg as [wg [u ta]]. split; [exact (ih wg wd)|].
  exists u. pose proof (VIsDefEq_weakN (VEnvWF_closed wf) ta (oldest_lift D cg)) as t.
  now rewrite (@vclosedN_vliftN_eq _ _ _ ca) in t.
Qed.

Definition GoodQuery E U G x y := VCtxWF E U G /\ VIsDefEqU E U G x y.

Lemma oldest_iff {E U G D x y} :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U D ->
  VCtxClosed G -> vclosedN (length G) x -> vclosedN (length G) y ->
  (GoodQuery E U (G ++ D) x y <-> GoodQuery E U G x y).
Proof.
  intros wf inj wd cg cx cy.
  pose proof (oldest_lift D cg) as w.
  assert (iff : VCtxWF E U (G ++ D) ->
    (VIsDefEqU E U (G ++ D) x y <-> VIsDefEqU E U G x y)).
  { intro big. pose proof (@defeq_weakN_iff E inj U _ _ _ _ x y big w) as eq.
    now rewrite (@vclosedN_vliftN_eq _ _ _ cx), (@vclosedN_vliftN_eq _ _ _ cy) in eq. }
  split; intros [wg eq].
  - exact (conj (VCtxWF_weakN_inv wf inj w wg) (proj1 (iff wg) eq)).
  - pose proof (oldest_context wf wg wd) as big.
    exact (conj big (proj2 (iff big) eq)).
Qed.

Definition tableQuery E c ci U G x y M :=
  GoodQuery E U (erase_at_ctx c ci M G) (erase_at c M G x) (erase_at c M G y).

Lemma packed_query_iff {E c ci U G x y} :
  VEnvWF E -> DefEqInjectivity E -> VConstantWF E ci ->
  ScopeCheck U G x y ->
  let N := visible c G x y in ac_verts_valid ci U N ->
  (tableQuery E c ci U G x y (pack N ++ N) <-> tableQuery E c ci U G x y (pack N)).
Proof.
  intros wf inj ct [cg [_ [cx [_ [cy _]]]]] N ok.
  destruct (visible_spec c G x y) as [ig [ix iy]].
  set (M := pack N).
  pose proof (@ac_cbot_wf E ci wf ct U N ok) as tail.
  pose proof (@ac_cbot_wf E ci wf ct U M (visible_sub ok (@pack_subset N))) as keep.
  assert (bound : forall ls, In ls N -> slot M ls < length (ac_cbot ci M)).
  { intros ls h. unfold ac_cbot. rewrite length_map. exact (slot_packed h). }
  assert (closed : VCtxClosed (erase_at_ctx c ci M G)).
  { apply erase_ctx_closed; [exact cg|exact (VCtxWF_closed (VEnvWF_closed wf) keep)|].
    intros ls h. exact (bound ls (ig ls h)). }
  unfold tableQuery, erase_at, erase_at_ctx.
  rewrite (@erase_ctx_same c (slot (M++N)) (slot M) G (fun l h => slot_packed_prefix (ig l h))),
          (@erase_same c (slot (M++N)) (slot M) _ x (fun l h => slot_packed_prefix (ix l h))),
          (@erase_same c (slot (M++N)) (slot M) _ y (fun l h => slot_packed_prefix (iy l h))).
  unfold ac_cbot. rewrite map_app, app_assoc.
  apply (oldest_iff wf inj tail closed); unfold erase_at_ctx; rewrite length_app, erase_c_ctx_length.
  - apply erase_closed; [exact cx|]. intros ls h. exact (bound ls (ix ls h)).
  - apply erase_closed; [exact cy|]. intros ls h. exact (bound ls (iy ls h)).
Qed.

Theorem packed_convert {E F c ci U G x y} :
  VEnvWF E -> DefEqInjectivity E -> VConstantWF E ci ->
  venv_add_const E c ci = Some F ->
  let N := visible c G x y in
  ((ScopeCheck U G x y /\ ac_verts_valid ci U N) /\
    tableQuery E c ci U G x y (pack N) <-> VCtxWF F U G /\ VIsDefEqU F U G x y).
Proof.
  intros wf inj ct add N. set (M := pack N ++ N).
  assert (sub : incl N M) by (apply incl_appr, incl_refl).
  destruct (visible_spec c G x y) as [cg [cx cy]].
  pose proof (incl_tran cg sub) as ig.
  pose proof (incl_tran cx sub) as ix.
  pose proof (incl_tran cy sub) as iy.
  assert (valid : ac_verts_valid ci U N -> ac_verts_valid ci U M).
  { intro ok. exact (visible_app (visible_sub ok (@pack_subset N)) ok). }
  split.
  - intros [[scope ok] small].
    destruct (proj2 (@packed_query_iff E c ci U G x y wf inj ct scope ok) small)
      as [we [T eq]].
    destruct scope as [cg' [lg [cx' [lx [cy' ly]]]]].
    change (VCtxWF E U (erase_at_ctx c ci M G)) in we.
    change (VIsDefEq E U (erase_at_ctx c ci M G) (erase_at c M G x) (erase_at c M G y) T) in eq.
    unfold erase_at_ctx, erase_at in we, eq.
    rewrite (@erase_ctx_same c (slot M) (ideq M) G (fun l h => slot_ideq (ig l h))) in we, eq.
    rewrite (@erase_same c (slot M) (ideq M) _ x (fun l h => slot_ideq (ix l h))),
            (@erase_same c (slot M) (ideq M) _ y (fun l h => slot_ideq (iy l h))) in eq.
    pose proof (@erase_raw_ctx E c ci F wf ct add U G M cg' lg (valid ok) ig we) as wg.
    split; [exact wg|]. eexists.
    exact (@ac_lift_back E c ci F wf ct add U (repEdges M) M G x y T
      (repEdges_valid (valid ok)) (valid ok) (edge_coverage (@repEdges_incl M)) wg we ig
      cx' lx ix cy' ly iy eq).
  - intros [wg eq].
    pose proof (proj2 (@erase_raw_convert E c ci F wf inj ct add U G x y) (conj wg eq))
      as [[scope ok] _].
    split; [exact (conj scope ok)|].
    apply (proj1 (@packed_query_iff E c ci U G x y wf inj ct scope ok)).
    exact (erase_forward wf inj ct add wg (valid ok) ig ix iy eq).
Qed.

Print Assumptions oldest_iff.
Print Assumptions packed_query_iff.
Print Assumptions packed_convert.
