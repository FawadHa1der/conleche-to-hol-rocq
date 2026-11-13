(** The parameter list in the accepted pass is exactly the parameter
    list of its executed positivity context. *)
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockTail.
Unset Implicit Arguments.
Module SourcePassContextParameters.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Theorem checked:forall ops env raw rec q ctx holes,
  checkBlockPass ops env raw rec=ret q->
  blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes)->
  passParams q=ctxParams ctx.
Proof.
  intros ops env raw rec q ctx holes run context;unfold checkBlockPass in run.
  apply bind_ok in run as[[envI[cvs p]][formers run]];apply bind_ok in run as[[ctors sorts][constructors run]];
    apply bind_ok in run as[[actual actualHoles][contextRun run]];apply bind_ok in run as[[reading classes][classRun run]];
    apply bind_ok in run as[[kinds[normals middle]][positive run]];apply bind_ok in run as[final[seeds run]].
  inversion run;subst q;cbn[passShape passFormers passEnv passParams]in *.
  rewrite contextRun in context;inversion context;reflexivity.
Qed.
End SourcePassContextParameters.
Print Assumptions SourcePassContextParameters.checked.
