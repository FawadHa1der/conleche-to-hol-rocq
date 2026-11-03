(** Successful source quotient runs expose exactly the stored recursor's
    level and argument arities. No additional checker guard is introduced. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BasisSyntax IotaExecution IotaRunFacts MajorPreparation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotRunShapes.
Import BlockInstallation.
Module B:=BasisSyntax.
Section Shapes.
Variable env:Env.
Theorem lift : forall mode calls d e reduct us,
  Env_find env quotLiftName=Some B.quotLiftStored ->
  getAppFn e=EConst quotLiftName us ->
  MajorPreparation.runIota mode calls env d e=ret(Some reduct) ->
  exists u v A R D f h major,
    e=mkAppN(EConst quotLiftName[u;v])[A;R;D;f;h;major].
Proof.
  intros mode calls d e reduct us hfind hhead hr.
  destruct(IotaRunFacts.iota_success mode(MajorPreparation.fullOps calls)
    (MajorPreparation.prepareMajor mode calls)env d e reduct hr)
    as[c[levels[cv[mi[rp[rules[prepared[hh[hc[ha[hu rest]]]]]]]]]]].
  rewrite hhead in hh;inversion hh;subst c levels.
  rewrite hfind in hc;inversion hc;subst cv mi rp rules.
  change(length us=2)in hu;destruct us as[|u us];[discriminate|].
  destruct us as[|v us];[discriminate|];destruct us;[|discriminate].
  change(length(getAppArgs e)=6)in ha.
  destruct(getAppArgs e)as[|A args]eqn:he;[discriminate|].
  destruct args as[|R args];[discriminate|];destruct args as[|D args];[discriminate|].
  destruct args as[|f args];[discriminate|];destruct args as[|h args];[discriminate|].
  destruct args as[|major args];[discriminate|];destruct args;[|discriminate].
  exists u,v,A,R,D,f,h,major;pose proof(mkAppN_getApp e)as hx;rewrite hhead,he in hx;exact(eq_sym hx).
Qed.
Theorem induction : forall mode calls d e reduct us,
  Env_find env quotIndName=Some B.quotIndStored ->
  getAppFn e=EConst quotIndName us ->
  MajorPreparation.runIota mode calls env d e=ret(Some reduct) ->
  exists u A R motive f major,
    e=mkAppN(EConst quotIndName[u])[A;R;motive;f;major].
Proof.
  intros mode calls d e reduct us hfind hhead hr.
  destruct(IotaRunFacts.iota_success mode(MajorPreparation.fullOps calls)
    (MajorPreparation.prepareMajor mode calls)env d e reduct hr)
    as[c[levels[cv[mi[rp[rules[prepared[hh[hc[ha[hu rest]]]]]]]]]]].
  rewrite hhead in hh;inversion hh;subst c levels.
  rewrite hfind in hc;inversion hc;subst cv mi rp rules.
  change(length us=1)in hu;destruct us as[|u us];[discriminate|];destruct us;[|discriminate].
  change(length(getAppArgs e)=5)in ha.
  destruct(getAppArgs e)as[|A args]eqn:he;[discriminate|].
  destruct args as[|R args];[discriminate|];destruct args as[|motive args];[discriminate|].
  destruct args as[|f args];[discriminate|];destruct args as[|major args];[discriminate|].
  destruct args;[|discriminate].
  exists u,A,R,motive,f,major;pose proof(mkAppN_getApp e)as hx;rewrite hhead,he in hx;exact(eq_sym hx).
Qed.
End Shapes.
End SourceQuotRunShapes.
Print Assumptions SourceQuotRunShapes.lift.
Print Assumptions SourceQuotRunShapes.induction.
