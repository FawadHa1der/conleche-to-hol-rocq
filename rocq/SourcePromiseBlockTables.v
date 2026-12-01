(** Actual structure projection-table validation and ordered local
    installation. Later members see precisely the tables already pushed;
    failures preserve full diagnostics and do not issue later queries. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockTail SourceIndex CachedGuards
 SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticBlockTail SourcePromiseQueryProgram
 SourcePromiseState SourcePromiseMappedState SourcePromiseMappedBind SourcePromiseMappedOutput SourcePromiseStateViews
 SourcePromiseBlockOps SourcePromiseGuardQueries SourcePromiseReductionQueries SourcePromiseIndexQueries SourcePromiseQueryGuard ScanTypes.
Import ListNotations BlockInstallation UniformBlockInstall SourcePromiseBlockOps.
Unset Implicit Arguments.
Module SourcePromiseBlockTables.
Module S:=SourcePromiseState.
Module O:=SourcePromiseBlockOps.
Module M:=SourcePromiseMappedState.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseGuardQueries.
Module D:=SourceDiagnosticBlockTail.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Definition scoped lps np b:=G.andThen(G.andThen(Q.ret bool(negb(hasFvar b)&&allLevelParamsDefined lps b))(G.resolution b))
 (Q.ret bool(looseBVarsBounded(np+1)b)).
Definition bodiesOk nf lps np bodies:=G.andThen(Q.ret bool(List.length bodies=?nf))
 (SourcePromiseReductionQueries.all(scoped lps np)bodies).
Definition unused t:=Q.bind(option ProjTable)bool(SourcePromiseIndexQueries.table t)(fun found=>Q.ret bool(negb(isSome found))).
Local Open Scope promise_block_scope.
Definition table t c lps np nf sort guards cv:S.CheckCM ProjTable:=
 bodies<-unwrap Internal CtorTelescope(text("direct structure: projection bodies"%string))(structProjBodies t np nf(cv_type cv));;
 SourcePromiseQueryGuard.guard(bodiesOk nf lps np bodies)Internal LooseVariable(text("direct structure: projection body scoping"%string));;
 SourcePromiseQueryGuard.guard(G.known t)Internal MissingContainer(text("direct structure: projection table before its structure"%string));;
 SourcePromiseQueryGuard.guard(unused t)Invalid DuplicateName(text("projection table taken"%string));;
 ret(mkProjTable t lps np c nf sort bodies guards).
Definition member p(entry:B.MemberShape*(list(ConstantVal*nat)*list(list Level))):S.CheckCM(option ProjTable):=
 let '(ms,(ctors,sortss)):=entry in match ctors,sortss with
 |[(cv,nf)],[sorts]=>if B.ms_nIdx ms=?0 then
 item<-table(cv_name(B.ms_cvT ms))(cv_name cv)(B.blockLps p)(B.bs_nP p)nf(B.bs_resSort p)
 (structProjGuards(cv_type cv)(B.bs_nP p)nf sorts)cv;;ret(Some item)
 else ret None|_,_=>ret None end.
Fixpoint tables p entries:S.CheckCM(list ProjTable):=match entries with
 |[]=>ret []|entry::rest=>item<-member p entry;;match item with
 |None=>tables p rest|Some item=>SourcePromiseStateViews.table _ item(S.bind(tables p rest)(fun tail=>S.ret(item::tail)))end end.
Definition applyTable fe(item:option ProjTable):=match item with None=>fe|Some item=>SourceIndex.pushTable fe item end.
Definition sourceMember p(entry:B.MemberShape*(list(ConstantVal*nat)*list(list Level)))fe:=
 let '(ms,(ctors,sortss)):=entry in match ctors,sortss with
 |[(cv,nf)],[sorts]=>if B.ms_nIdx ms=?0 then
 D.checkStructProjTable(cv_name(B.ms_cvT ms))(cv_name cv)(B.blockLps p)(B.bs_nP p)nf(B.bs_resSort p)
 (structProjGuards(cv_type cv)(B.bs_nP p)nf sorts)cv fe
 else SourceDiagnosticState.ret fe|_,_=>SourceDiagnosticState.ret fe end.
Theorem scope_exact fe lps np b:Q.interpret _ (scoped lps np b)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 negb(hasFvar b)&&allLevelParamsDefined lps b&&CachedGuards.constsResolveFP fe b&&looseBVarsBounded(np+1)b.
Proof. unfold scoped;rewrite !G.and_exact,G.resolution_exact;reflexivity. Qed.
Theorem bodies_exact fe nf lps np bodies:Q.interpret _ (bodiesOk nf lps np bodies)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 (List.length bodies=?nf)&&forallb(fun b=>negb(hasFvar b)&&allLevelParamsDefined lps b&&CachedGuards.constsResolveFP fe b&&looseBVarsBounded(np+1)b)bodies.
Proof.
 unfold bodiesOk;rewrite G.and_exact,SourcePromiseReductionQueries.all_exact.
 assert(Each:forallb(fun b=>Q.interpret _ (scoped lps np b)(SourceIndex.find fe)(SourceIndex.rawTable fe))bodies=
 forallb(fun b=>negb(hasFvar b)&&allLevelParamsDefined lps b&&CachedGuards.constsResolveFP fe b&&looseBVarsBounded(np+1)b)bodies).
 { induction bodies;[reflexivity|cbn[forallb];rewrite scope_exact,IHbodies;reflexivity]. }
 rewrite Each;reflexivity.
Qed.
Theorem unused_exact fe t:Q.interpret _ (unused t)(SourceIndex.find fe)(SourceIndex.rawTable fe)=negb(isSome(SourceIndex.findTable fe t)).
Proof. unfold unused;rewrite Q.bind_interpret,SourcePromiseIndexQueries.table_exact;reflexivity. Qed.
Theorem table_same fe t c lps np nf sort guards cv:M.Mapped ProjTable SourceIndex.Indexed fe(SourceIndex.pushTable fe)
 (table t c lps np nf sort guards cv)(D.checkStructProjTable t c lps np nf sort guards cv fe).
Proof.
 unfold table,D.checkStructProjTable.
 apply M.bind_same;[apply O.unwrap_same|intro].
 apply M.bind_same;[apply SourcePromiseQueryGuard.same;apply bodies_exact|intro].
 apply M.bind_same;[apply SourcePromiseQueryGuard.same;reflexivity|intro].
 apply M.bind_same;[apply SourcePromiseQueryGuard.same;apply unused_exact|intro].
 apply M.ret_same.
Qed.
Theorem member_same fe p entry:M.Mapped _ _ fe(applyTable fe)(member p entry)(sourceMember p entry fe).
Proof.
 destruct entry as[ms[ctors sortss]];unfold member,sourceMember.
 destruct ctors as[|[cv nf][|c cs]],sortss as[|sorts[|us ss]];try apply M.ret_same.
 destruct(B.ms_nIdx ms=?0);[apply SourcePromiseMappedOutput.map;apply table_same|apply M.ret_same].
Qed.
Theorem tables_same p entries:forall fe,M.Mapped _ _ fe(fun items=>SourceIndex.pushTables items fe)(tables p entries)(D.checkBlockTables p entries fe).
Proof.
 induction entries as[|[ms[ctors sortss]]rest IH];intro fe;[apply M.ret_same|].
 cbn[tables D.checkBlockTables].
 eapply SourcePromiseMappedBind.bind;[apply member_same|intros[item|]].
 - apply SourcePromiseStateViews.table_mapped;apply SourcePromiseMappedOutput.map;apply IH.
 - apply IH.
Qed.
End SourcePromiseBlockTables.
Print Assumptions SourcePromiseBlockTables.tables_same.
