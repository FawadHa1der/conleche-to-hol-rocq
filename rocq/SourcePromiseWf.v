(** Complete Nat.div/mod pin-variant checking with deferred queries.
    Old-view recursive checks remain separate from post-overlay stored
    guards. Failed variants retain their actual cache and reason strings. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall NatOperationChecks NatWfChecks SourceIndex SourceIndexBelow CachedWfPins
 ScanTypes DisplayName SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticWf
 SourcePromiseState SourcePromiseCore SourcePromiseBranch SourcePromiseGuardQueries SourcePromiseWfQueries
 SourcePromiseQueryProgram SourcePromiseOverlayQueries SourcePromiseIndexQueries SourcePromiseReadBind.
Import ListNotations BlockInstallation NatOperationChecks NatWfChecks.
Unset Implicit Arguments.
Module SourcePromiseWf.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module R:=SourceDiagnosticResult.
Module B:=SourcePromiseBranch.
Module G:=SourcePromiseGuardQueries.
Module W:=SourcePromiseWfQueries.
Module Q:=SourcePromiseQueryProgram.
Module O:=SourcePromiseOverlayQueries.
Module I:=SourcePromiseIndexQueries.
Module D:=SourceDiagnosticWf.
Module DS:=SourceDiagnosticState.
Fixpoint certificates r c value stmts proofs:S.CheckCM bool:=match stmts,proofs with
 |[],[]=>S.ret true
 |(hyps,eqE)::rest,proof::prest=>B.choose(W.certGuard c value hyps eqE proof)
 (let applied:=divModCertApplied(substConstAll c value proof)(map(substConst0 c value)hyps)in
 S.bind(C.infer r 4 applied)(fun tp=>S.bind(C.defeq r 4 tp(substConst0 c value eqE))(fun ok=>
 if ok then certificates r c value rest prest else S.ret false)))(S.ret false)
 |_,_=>S.ret false end.
Fixpoint types r pins:S.CheckCM bool:=match pins with
 |[]=>S.ret true|(n,ty)::rest=>S.bind(S.reads(W.typeStored n))(fun stored=>S.bind(C.defeq r 0 stored ty)
 (fun ok=>if ok then types r rest else S.ret false))end.
Definition variant r c value ps:S.CheckCM bool:=S.bind(types r(divModTypePins ps c))(fun okTypes=>if okTypes then
 S.bind(C.defeq r 0 value(divModDeclPin ps c))(fun okPin=>if okPin then
 certificates r c value(divModCertStmts c)(divModCertProofs ps c)else S.ret false)else S.ret false).
Fixpoint loop r c value pins tried:S.CheckCM unit:=match pins with
 |[]=>S.lift(R.fail Unsupported NativeNatUnsupported(D.exhausted c tried))
 |ps::rest=>B.choose(G.andThen(W.pinGuard ps c)(W.certsGuard ps c value))
 (S.bind(variant r c value ps)(fun ok=>if ok then S.ret tt else loop r c value rest(tried++[D.reason ps])))
 (loop r c value rest(tried++[D.absent ps]))end.
Definition found r pins c answer:S.CheckCM unit:=match answer with
 |Some(CIDefn _ value _)=>loop r c value pins[]
 |_=>S.lift(R.fail Internal NativeNatUnsupported(D.text("Nat.div/mod operation not stored ("%string)++DisplayName.render c++[41]))end.
Definition check r pins added c:S.CheckCM unit:=B.choose(O.withOverlay bool added(W.envGuard c))
 (S.bind(S.reads(O.withOverlay(option ConstantInfo)added(I.constant c)))(found r pins c))
 (S.lift(R.fail Unsupported NativeNatUnsupported(D.text("unsupported Nat.div/mod environment ("%string)++DisplayName.render c++[41]))).
Definition sourceFound r fe pins c answer:DS.CheckCM unit:=match answer with
 |Some(CIDefn _ value _)=>D.loop r fe c value pins[]
 |_=>DS.lift(R.fail Internal NativeNatUnsupported(D.text("Nat.div/mod operation not stored ("%string)++DisplayName.render c++[41]))end.
Theorem certificates_same fe r q c value stmts:C.Related fe r q->forall proofs,
 S.Same fe(certificates r c value stmts proofs)(D.certificates q fe c value stmts proofs).
Proof.
 intro Same;induction stmts as[|[hyps eqE]rest IH];intros[|proof prest];try apply S.ret_same.
 cbn[certificates D.certificates];apply B.source;[apply W.cert_exact| |apply S.ret_same].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro tp].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[apply IH|apply S.ret_same]].
Qed.
Theorem types_same fe r q pins:C.Related fe r q->S.Same fe(types r pins)(D.types q fe pins).
Proof.
 intro Same;induction pins as[|[n ty]rest IH];[apply S.ret_same|].
 cbn[types D.types].
 change(S.Same fe(S.bind(S.reads(W.typeStored n))(fun stored=>S.bind(C.defeq r 0 stored ty)(fun ok=>if ok then types r rest else S.ret false)))
 (DS.bind(DS.ret(CachedWfPins.typeStored fe n))(fun stored=>DS.bind(SourceDiagnosticCore.defeq q 0 stored ty)(fun ok=>if ok then D.types q fe rest else DS.ret false)))).
 apply S.bind_same;[rewrite<-W.type_exact;apply S.reads_same|intro stored].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[exact IH|apply S.ret_same]].
Qed.
Theorem variant_same fe r q c value ps:C.Related fe r q->S.Same fe(variant r c value ps)(D.variant q fe c value ps).
Proof.
 intro Same;unfold variant,D.variant;apply S.bind_same;[apply types_same;exact Same|intros[];[|apply S.ret_same]].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[apply certificates_same;exact Same|apply S.ret_same]].
Qed.
Theorem loop_same fe r q c value pins:C.Related fe r q->forall tried,S.Same fe(loop r c value pins tried)(D.loop q fe c value pins tried).
Proof.
 intro Same;induction pins as[|ps rest IH];intro tried;[apply S.lift_same|].
 cbn[loop D.loop];apply B.source;[rewrite G.and_exact,W.pin_exact,W.certs_exact;reflexivity| |apply IH].
 apply S.bind_same;[apply variant_same;exact Same|intros[];[apply S.ret_same|apply IH]].
Qed.
Theorem found_same fe r q pins c answer:C.Related fe r q->S.Same fe(found r pins c answer)(sourceFound q fe pins c answer).
Proof. intro Same;unfold found,sourceFound;destruct answer as[ci|];[destruct ci|];try apply S.lift_same;apply loop_same;exact Same. Qed.
Theorem check_same fe r q pins added c:C.Related fe r q->SourceIndexBelow.Below fe->
 S.Same fe(check r pins added c)(D.check q pins fe(SourceIndex.overlay fe added)c).
Proof.
 intros Same Below;unfold check,D.check;apply B.source;[rewrite O.exact;[apply W.env_exact|exact Below]| |apply S.lift_same].
 change(S.Same fe(S.bind(S.reads(O.withOverlay(option ConstantInfo)added(I.constant c)))(found r pins c))
 (sourceFound q fe pins c(SourceIndex.find(SourceIndex.overlay fe added)c))).
 eapply(SourcePromiseReadBind.exact(option ConstantInfo)unit fe(O.withOverlay(option ConstantInfo)added(I.constant c))
 (SourceIndex.find(SourceIndex.overlay fe added)c)(found r pins c)(sourceFound q fe pins c)).
 - rewrite O.exact;[reflexivity|exact Below].
 - intro;apply found_same;exact Same.
Qed.
End SourcePromiseWf.
Print Assumptions SourcePromiseWf.check_same.
