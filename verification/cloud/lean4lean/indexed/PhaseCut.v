(** At D=U+1 the expensive free outside reply must be U+2.
    This already pays the high test. The singleton low probe
    for that coordinate cannot pass, so spend it on the marker. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel SparseGate HiddenModel HiddenCount WindowCount
  SignalRoute JointDeepBounds FilterHit PairTwoLists.
From Joint Require GuardLimit MarkerCount MarkerSplit PeakMachine PeakStatic DepthRows
  DepthTotal DepthTest JointDeepRows WinnerHeight TripleAsk TriplePack DepthRay
  TripleRead TripleShape TripleRow.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation point := GuardLimit.point.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation ccut h k := (S (bcut h k)).

Definition keep (x y:list nat) := if list_eq_dec Nat.eq_dec x y then false else true.
Definition skip h k j := TripleRead.anchor h k j (h+k).
Definition rest h k q f j := filter (keep (skip h k j)) (rows h k q f).
Definition cut h k q f j : batch :=
  ([]::point h::rest h k q f j,fun rs=>(hd 1 rs=?0) &&
   ((hd (ccut h k) (tl rs)<=?bcut h k) ||
    existsb (fun z=>z<=?bcut h k) (tl (tl rs)))).

Lemma shorter x xs : In x xs -> length (filter (keep x) xs)<length xs.
Proof.
  intro mem. destruct (in_split _ _ mem) as (l & r & ->).
  rewrite filter_app,!length_app. cbn [filter length].
  assert (off:keep x x=false) by (unfold keep;destruct (list_eq_dec _ _ _);congruence).
  rewrite off. pose proof (filter_length (keep x) l). pose proof (filter_length (keep x) r). lia.
Qed.

Lemma fit h k q f j : 0<h -> j<k -> bcut h k<=q -> fits h k q (cut h k q f j).
Proof.
  intros pos lt cap. destruct (@marked_fit h k q f pos ltac:(lia) cap) as [price low].
  unfold marked in price,low. cbn [fst length] in price,low.
  unfold fits,cut,rest. cbn [fst length]. split.
  - assert (mem:In (skip h k j) (rows h k q f)).
    { unfold rows,DepthRows.rows. apply in_or_app;right. apply in_or_app;left.
      apply in_map_iff. exists j. split;[reflexivity|apply in_seq;lia]. }
    pose proof (shorter mem). lia.
  - constructor;[constructor|]. constructor.
    + rewrite GuardLimit.point_eq. apply JointDeepBounds.repeat_ok;lia.
    + inversion low as [|? ? ? tail];subst. apply Forall_forall. intros x m. apply filter_In in m as [m _].
      now apply (proj1 (Forall_forall _ _) tail x m).
Qed.

Lemma expensive h k j u : j<k -> bcut h k<val (axis (h+j)) u ->
  bcut h k<val (skip h k j) u.
Proof.
  intros lt high. eapply Nat.lt_le_trans;[exact high|]. apply GuardLimit.monotone,axis_le.
  apply (@TripleShape.enabled h k j (h+k) lt (TripleRow.solo h k j));[now left|lia].
Qed.

Lemma erase x xs u b : b<val x u ->
  existsb (fun z=>z<=?b) (answer (filter (keep x) xs) u)=true <->
  existsb (fun z=>z<=?b) (answer xs u)=true.
Proof.
  intro high. unfold answer. rewrite !existsb_exists. split;intros [v [m ok]];
    apply in_map_iff in m as [y [<- mem]];exists (val y u);split;try assumption;(apply in_map_iff;exists y;split;[reflexivity|]).
  - apply filter_In in mem;tauto.
  - apply filter_In. split;[assumption|]. unfold keep.
    destruct (list_eq_dec _ _ _);[subst;apply Nat.leb_le in ok;lia|reflexivity].
Qed.

Theorem read h k q f j u : 0<h -> j<k -> h+k<q -> vlevel_wf (width h k) u ->
  DepthRows.known h k q u f -> route h k j u -> val (axis (h+j)) u=ccut h k ->
  (result (cut h k q f j) u=true <-> PeakMachine.total h k u).
Proof.
  intros pos lt gap wf known free price.
  assert (path:routes h k u) by (exists j;split;auto;lia).
  assert (high:PeakCuts.hit h k u (ccut h k)).
  { apply (@route_hit h k u _ j free). rewrite side_base by assumption. lia. }
  rewrite (@DepthRay.reduce h k u wf path).
  pose proof (@marked_read h k q f u pos gap known) as other.
  unfold result,marked in other. cbn [fst snd PeakStatic.answer map hd tl] in other.
  unfold cut,rest,result. cbn [fst snd PeakStatic.answer map hd tl].
  rewrite andb_true_iff,Nat.eqb_eq in other |- *. rewrite orb_true_iff.
  pose proof (@erase (skip h k j) (rows h k q f) u (bcut h k)
    (@expensive h k j u lt ltac:(lia))) as remove. unfold answer in remove. rewrite remove.
  destruct (val (point h) u<=?bcut h k);intuition discriminate.
Qed.

Print Assumptions shorter.
Print Assumptions fit.
Print Assumptions expensive.
Print Assumptions erase.
Print Assumptions read.
