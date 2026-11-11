(** The full positivity walk only opens the constructor telescope at its
    outer level. Normalizing field annotations does not alter the exact
    de Bruijn reading of the residual result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping
  SourceFrame ParameterContextBridge NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTailSyntax.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping NestedPositivity.
Section Tail.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Definition ExactTail j:=match j with
  |tele prog base nf j cur kinds fields res=>SourceFrame.Frame(base+j)cur->forall raw tail,
    InductiveBlocks.stripPis nf(readAt(base+j)cur)=Some(raw,tail)->readAt(base+j+nf)res=tail
  |_=>True end.
Theorem residual:forall j ts,PosD ops env ctx j ts->ExactTail j.
Proof.
  intros j ts deriv;induction deriv;cbn[ExactTail];try exact I.
  - intros frame raw tail strip;inversion strip;rewrite Nat.add_0_r;reflexivity.
  - intros frame raw tail strip.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ frame)as[head[scope[bound leaves]]].
    assert(opened:readAt(S(base+j))(instantiate1 b(EFVar(base+j)a)0)=closeN(base+j)1 b).
    { apply closeN_open_binder;[exact(SourceFrame.wscoped_range _ _ scope)|exact bound]. }
    cbn[readAt closeN InductiveBlocks.stripPis]in strip.
    destruct(InductiveBlocks.stripPis nf(closeN(base+j)1 b))as[[rawtail last]|]eqn:next;try discriminate.
    inversion strip;subst raw last.
    replace(base+j+S nf)with(base+S j+nf)by lia.
    apply(IHderiv2 ltac:(replace(base+S j)with(S(base+j))by lia;exact(SourceFrame.frame_open _ _ _ head scope bound leaves))rawtail tail).
    replace(base+S j)with(S(base+j))by lia;rewrite opened;exact next.
Qed.
End Tail.
End NestedTailSyntax.
Print Assumptions NestedTailSyntax.residual.
