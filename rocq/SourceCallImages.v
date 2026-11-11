(** Actual nested-hole read-back images stay in the parameter prefix.
    Progressive key scopes follow stack positions, so fresh and cached
    calls use the same exact substitution without a scoping oracle. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor FlatPosMono
  RestoredTelescopeReading RestoredPathDomains SourceNodeReadback CallSubstitutionSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCallImages.
Import BlockInstallation BlockPositivity BlockRecursors FlatPositivityMono.
Definition Progressive ctx prog:=forall i h,nth_error(rev prog)i=Some h->
  Forall(Scoped(hiAt ctx i))(keyArgs(holeKey h)).
Lemma progressive_tail:forall ctx h prog,Progressive ctx(h::prog)->Progressive ctx prog.
Proof.
  intros ctx h prog scoped i hole found;apply(scoped i hole).
  cbn[rev];rewrite nth_error_app1;[exact found|rewrite length_rev;rewrite <-length_rev;apply nth_error_Some;rewrite found;discriminate].
Qed.
Lemma progressive_head:forall ctx h prog,Progressive ctx(h::prog)->Forall(Scoped(hiAt ctx(length prog)))(keyArgs(holeKey h)).
Proof.
  intros ctx h prog scoped;apply(scoped(length prog)h);cbn[rev];rewrite nth_error_app2 by(rewrite length_rev;lia).
  rewrite length_rev,Nat.sub_diag;reflexivity.
Qed.
Lemma apps_scoped:forall args d f,Forall(Scoped d)args->Scoped d f->Scoped d(mkAppN f args).
Proof.
  induction args as[|a args IH];intros d f all head;[exact head|].
  inversion all as[|? ?[range bound]rest];subst;apply IH;[exact rest|].
  destruct head as[range' bound'];split;cbn[fvarRange bvarBound];lia.
Qed.
Theorem hole_scoped:forall ctx,Forall(Scoped(ctxNumParams ctx))(ctxParams ctx)->forall prog,Progressive ctx prog->
  forall i e,nestHoleImg ctx prog i=Some e->Scoped(ctxNumParams ctx)e.
Proof.
  intros ctx parameters prog;induction prog as[|h prog IH];intros progressive i e found;cbn[nestHoleImg]in found.
  - destruct((ctxNumParams ctx<=?i)&&(i<?hiAt ctx 0));try discriminate;inversion found;subst.
    apply apps_scoped;[exact parameters|split;cbn;lia].
  - pose proof(progressive_tail ctx h prog progressive)as tail.
    destruct(i=?hiAt ctx(length prog));[|exact(IH tail i e found)].
    inversion found;subst;apply apps_scoped;[|split;cbn;lia].
    apply Forall_forall;intros x inside;apply in_map_iff in inside as[a[<- member]].
    apply(RestoredPathDomains.replace_scoped a(hiAt ctx(length prog))(ctxNumParams ctx)(nestHoleImg ctx prog)).
    + exact(proj1(Forall_forall _ _)(progressive_head ctx h prog progressive)a member).
    + intros j y image;exact(proj2(IH tail j y image)).
    + split;[intros j y low image;exact(IH tail j y image)|].
      intros j low absent;destruct(Nat.lt_ge_cases j(ctxNumParams ctx));[assumption|].
      destruct(SourceNodeReadback.hole_present ctx prog j H low)as[y image];rewrite absent in image;discriminate.
Qed.
Theorem actual:forall ctx prog rp fvs i,
  Forall(Scoped(ctxNumParams ctx))(ctxParams ctx)->Progressive ctx prog->ctxNumParams ctx<=rp->i<=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->
  forall v,v<hiAt ctx(length prog)+i->Scoped(rp+length fvs)(CallSubstitutionSyntax.callSubst ctx prog fvs v).
Proof.
  intros ctx prog rp fvs i parameters progressive count fields vars v bound;unfold CallSubstitutionSyntax.callSubst.
  destruct(v<?ctxNumParams ctx)eqn:parameter.
  - apply Nat.ltb_lt in parameter;split;cbn;lia.
  - apply Nat.ltb_ge in parameter;destruct(v<?hiAt ctx(length prog))eqn:hole.
    + apply Nat.ltb_lt in hole;destruct(SourceNodeReadback.hole_present ctx prog v parameter hole)as[e image];rewrite image.
      destruct(hole_scoped ctx parameters prog progressive v e image)as[range closed];split;[lia|exact closed].
    + apply Nat.ltb_ge in hole;destruct(vars(v-hiAt ctx(length prog))ltac:(lia))as[ty found].
      rewrite(nth_error_nth fvs _ defaultExpr found);split;cbn;lia.
Qed.
End SourceCallImages.
Print Assumptions SourceCallImages.actual.
