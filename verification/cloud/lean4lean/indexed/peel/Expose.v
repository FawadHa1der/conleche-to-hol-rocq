(** Local payload exposure. A preceding forwarder must rebuild the
    following named application, whereas the final forwarder spends
    its depth directly on the payload. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine.
From Joint Require ComposeImage PolicyImage PolicyTrace.
From Front Require Import HeadScan HeadStep HeadPath.
From Front Require HeadExact.
From Bridge Require Release.
From Live Require Metadata.
From Depth Require Budget.
From Peel Require Strip Lookup Charge Relay.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition answer env ps g x (ds:list name) m f :=
  match ds with
  | []=>if 0<?m then core (S f) env ps g x else Decline OutOfFuel
  | _::_=>if (length ds<?m) && (1<=?f) && (Charge.prior env ds<=?f)
          then core (f-Charge.final_depth env ds) env ps g x else Decline OutOfFuel
  end.

Lemma first env w n ds :
  path (Strip.erase env) w (n::ds) [] ->
  exists t,w=n::t /\ Relay.ordinary env n.
Proof.
  intro route. inversion route as [|i t u es r hit sub];subst.
  exists t. split;[reflexivity|]. left.
  destruct (@Lookup.forward env n u hit) as (j & ty & hint & k & b & a & get).
  exists j,ty,hint, (Some (ELam k b a (Metadata.layers (Strip.depth env n) (wrap u (EBVar 0))))).
  exact get.
Qed.

Lemma advance env ps g x k n ds m f :
  (if enter false f && (Strip.depth env k+2<=?f)
   then answer env ps g x (n::ds) m f else Decline OutOfFuel)=
   answer env ps g x (k::n::ds) (S m) f.
Proof.
  unfold answer. rewrite Charge.shorter,Charge.final_more.
  change (enter false f) with (1<=?f).
  replace (length (k::n::ds)<?S m) with (length (n::ds)<?m) by reflexivity.
  assert (both:(Nat.max (Strip.depth env k+2) (Charge.prior env (n::ds))<=?f)=
    ((Strip.depth env k+2<=?f) && (Charge.prior env (n::ds)<=?f))).
  { apply Bool.eq_true_iff_eq. now rewrite andb_true_iff,!Nat.leb_le,Nat.max_lub_iff. }
  rewrite both. now destruct (_<?_), (1<=?f), (Strip.depth env k+2<=?f).
Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Theorem rounds x w ds m f :
  program g x -> path (Strip.erase env) w ds [] ->
  run m f (wrap w x)=answer env ps g x ds m f.
Proof.
  intros pg route. remember (@nil name) as r in route.
  revert m. induction route as [w|k t u ds r hit sub ih];intro m.
  - subst w. destruct m as [|m];[reflexivity|].
    exact (@ComposeImage.local mode env ps g (Arrows.leaf 0) x m f false pg).
  - subst r. destruct m as [|m];[reflexivity|].
    pose proof (@Lookup.forward env k u hit) as row.
    change (wrap (k::t) x) with (start false (call k (wrap t x))).
    destruct ds as [|n ds].
    + assert (empty:u++t=[]) by now inversion sub.
      apply app_eq_nil in empty as [-> ->].
      change (wrap [] x) with x.
      rewrite (@Relay.expose mode env ps g false m f k (Strip.depth env k) x row pg).
      unfold answer.
      change (Charge.prior env [k]) with 0.
      change (Charge.final_depth env [k]) with (Strip.depth env k).
      change (length [k]<?S m) with (0<?m).
      change (enter false f) with (1<=?f).
      change (0<=?f) with true. now rewrite andb_true_r,andb_comm.
    + destruct (@first env _ n ds sub) as (v & eq & found).
      rewrite (@Relay.next mode env ps g false m f k (Strip.depth env k) u t x n v
                 row eq found (Release.local_safe pg)).
      rewrite eq in ih. change (call n (wrap v x)) with (wrap (n::v) x).
      rewrite (ih eq_refl m). apply advance.
Qed.

Theorem method x w ds f :
  program g x -> path (Strip.erase env) w ds [] ->
  whnf_method (checker_mode mode (S f) env ps) g (wrap w x)=
    answer env ps g x ds (whnf_round_limit mode) f.
Proof. intros pg route. exact (@rounds x w ds _ f pg route). Qed.
End Run.

Theorem public env ps g x w ds f :
  program g x -> path (Strip.erase env) w ds [] -> core_supported env x=true ->
  whnf (S f) env ps g (wrap w x)=answer env ps g x ds normal_whnf_rounds f.
Proof.
  intros pg route ok. unfold whnf,checker. rewrite HeadExact.supported,ok.
  exact (@method NormalReduction env ps g x w ds f pg route).
Qed.

Theorem image env ps g x w ds y :
  program g x -> path (Strip.erase env) w ds [] -> core_supported env x=true ->
  ((exists fuel,whnf fuel env ps g (wrap w x)=Accept y) <->
   length ds<normal_whnf_rounds /\ PolicyImage.image x y).
Proof.
  intros pg route ok. generalize (@public env ps g x w ds).
  intro calc. split.
  - intros [[|f] yes];[discriminate|]. rewrite (calc f pg route ok) in yes.
    destruct ds as [|k ds].
    + split;[apply Nat.ltb_lt;reflexivity|exact (PolicyImage.sound pg yes)].
    + unfold answer in yes. destruct (_ && _) eqn:en;[|discriminate].
      apply andb_true_iff in en as [en _]. apply andb_true_iff in en as [lt _].
      split;[now apply Nat.ltb_lt|exact (PolicyImage.sound pg yes)].
  - intros [fits [walk normal]]. destruct (count_path walk) as [n steps].
    exists (S (n+2+Charge.prior env ds+Charge.final_depth env ds)).
    rewrite (calc _ pg route ok).
    destruct ds as [|k ds].
    + unfold answer. change (0<?normal_whnf_rounds) with true.
      apply (core_complete _ _ pg steps normal). lia.
    + unfold answer. rewrite (proj2 (Nat.ltb_lt _ _) fits).
      set (f:=n+2+Charge.prior env (k::ds)+Charge.final_depth env (k::ds)).
      rewrite (proj2 (Nat.leb_le 1 f) ltac:(unfold f;lia)),
        (proj2 (Nat.leb_le (Charge.prior env (k::ds)) f) ltac:(unfold f;lia)).
      apply (core_complete _ _ pg steps normal). lia.
Qed.

Theorem halts env ps g p t w ds :
  program g (emit p t) -> path (Strip.erase env) w ds [] -> core_supported env (emit p t)=true ->
  ((exists fuel y,whnf fuel env ps g (wrap w (emit p t))=Accept y) <->
   length ds<normal_whnf_rounds /\ wh_halts (forget t)).
Proof.
  intros pg route ok. rewrite <-(@PolicyTrace.reaches p t). split.
  - intros (f & y & yes). destruct (proj1 (@image env ps g _ w ds y pg route ok)
      (ex_intro _ f yes)) as [fits out]. split;[exact fits|now exists y].
  - intros [fits [y out]]. destruct (proj2 (@image env ps g _ w ds y pg route ok)
      (conj fits out)) as [f yes]. now exists f,y.
Qed.

Print Assumptions first.
Print Assumptions advance.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
Print Assumptions image.
Print Assumptions halts.
