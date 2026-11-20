(** Actual Nat pin-variant checking with the source's accumulated reason
    strings. A failed variant continues from its real cache successor;
    recursive query errors propagate rather than becoming failed variants. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall NatOperationChecks NatWfChecks SourceIndex CachedWfPins CachedWfChecks
 DisplayName ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore.
Import ListNotations BlockInstallation NatOperationChecks NatWfChecks.
Unset Implicit Arguments.
Module SourceDiagnosticWf.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Definition text:=ScanTypes.bytes.
Definition reason ps:=DisplayName.characters(toolchain ps)++text(": a type pin or the pin not definitionally equal, or a certificate failed"%string).
Definition absent ps:=DisplayName.characters(toolchain ps)++text(": pin or certificate ground constants absent"%string).
Fixpoint reasons(xs:list(list nat)):=match xs with []=>[]|x::rest=>x++match rest with []=>[]|_=>text("; "%string)++reasons rest end end.
Definition exhausted c tried:=text("unsupported Nat.div/mod spelling ("%string)++DisplayName.render c++text(": no pin variant matched "%string)++[8212;32]++reasons tried++[41].
Fixpoint certificates r fe c value stmts proofs:S.CheckCM bool:=match stmts,proofs with
  |[],[]=>S.ret true
  |(hyps,eqE)::rest,proof::prest=>if CachedWfPins.certGuard fe c value hyps eqE proof then
    let applied:=divModCertApplied(substConstAll c value proof)(map(substConst0 c value)hyps)in
    S.bind(C.infer r 4 applied)(fun tp=>
    S.bind(C.defeq r 4 tp(substConst0 c value eqE))(fun ok=>
      if ok then certificates r fe c value rest prest else S.ret false))
    else S.ret false
  |_,_=>S.ret false end.
Fixpoint types r fe pins:S.CheckCM bool:=match pins with
  |[]=>S.ret true|(n,ty)::rest=>S.bind(C.defeq r 0(CachedWfPins.typeStored fe n)ty)
    (fun ok=>if ok then types r fe rest else S.ret false)end.
Definition variant r fe c value ps:S.CheckCM bool:=
  S.bind(types r fe(divModTypePins ps c))(fun okTypes=>if okTypes then
    S.bind(C.defeq r 0 value(divModDeclPin ps c))(fun okPin=>if okPin then
      certificates r fe c value(divModCertStmts c)(divModCertProofs ps c)else S.ret false)
    else S.ret false).

Fixpoint loop r fe c value pins tried:S.CheckCM unit:=match pins with
 |[]=>S.lift(R.fail Unsupported NativeNatUnsupported(exhausted c tried))
 |ps::rest=>if CachedWfPins.pinGuard ps fe c&&CachedWfPins.certsGuard ps fe c value then
 S.bind(variant r fe c value ps)(fun ok=>if ok then S.ret tt else loop r fe c value rest(tried++[reason ps]))
 else loop r fe c value rest(tried++[absent ps])end.
Definition check r pins fe after c:S.CheckCM unit:=
 if CachedWfPins.envGuard after c then match SourceIndex.find after c with
 |Some(CIDefn _ value _)=>loop r fe c value pins[]
 |_=>S.lift(R.fail Internal NativeNatUnsupported(text("Nat.div/mod operation not stored ("%string)++DisplayName.render c++[41]))end
 else S.lift(R.fail Unsupported NativeNatUnsupported(text("unsupported Nat.div/mod environment ("%string)++DisplayName.render c++[41])).
Theorem certificates_refine r q fe c value stmts:C.Related r q->forall proofs,
 S.Refines(certificates r fe c value stmts proofs)(CachedWfChecks.certificates q fe c value stmts proofs).
Proof.
 intro Same;induction stmts as[|[hyps eqE]rest IH];intros[|proof prest];try apply S.ret_refines.
 cbn[certificates CachedWfChecks.certificates];destruct(CachedWfPins.certGuard fe c value hyps eqE proof);[|apply S.ret_refines].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro tp].
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[apply IH|apply S.ret_refines]].
Qed.
Theorem types_refine r q fe pins:C.Related r q->S.Refines(types r fe pins)(CachedWfChecks.types q fe pins).
Proof.
 intro Same;induction pins as[|[n ty]rest IH];[apply S.ret_refines|].
 cbn[types CachedWfChecks.types];apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[exact IH|apply S.ret_refines]].
Qed.
Theorem variant_refines r q fe c value ps:C.Related r q->S.Refines(variant r fe c value ps)(CachedWfChecks.variant q fe c value ps).
Proof.
 intro Same;unfold variant,CachedWfChecks.variant;apply S.bind_refines;[apply types_refine;exact Same|intros[];[|apply S.ret_refines]].
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[apply certificates_refine;exact Same|apply S.ret_refines]].
Qed.
Theorem loop_refines r q fe c value pins:C.Related r q->forall tried,
 S.Refines(loop r fe c value pins tried)(CachedWfChecks.loop q fe c value pins).
Proof.
 intro Same;induction pins as[|ps rest IH];intro tried;[intro s;reflexivity|].
 cbn[loop CachedWfChecks.loop];destruct(CachedWfPins.pinGuard ps fe c&&CachedWfPins.certsGuard ps fe c value);[|apply IH].
 apply S.bind_refines;[apply variant_refines;exact Same|intros[];[apply S.ret_refines|apply IH]].
Qed.
Theorem check_refines r q pins fe after c:C.Related r q->S.Refines(check r pins fe after c)(CachedWfChecks.check q pins fe after c).
Proof.
 intro Same;unfold check,CachedWfChecks.check;destruct(CachedWfPins.envGuard after c);[|intro s;reflexivity].
 destruct(SourceIndex.find after c)as[ci|];[destruct ci|];try(intro s;reflexivity).
 apply loop_refines;exact Same.
Qed.
End SourceDiagnosticWf.
Print Assumptions SourceDiagnosticWf.loop_refines.
Print Assumptions SourceDiagnosticWf.check_refines.
