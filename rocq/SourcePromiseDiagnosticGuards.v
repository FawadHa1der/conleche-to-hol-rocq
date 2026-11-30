(** Exact diagnostic header/value guards as explicit deferred-query
    programs. Pure guards retain their original short-circuit order and
    failures retain their complete source text. No unresolved promise
    is replaced by an empty slot during evaluation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreLiteralGuards SourceIndex
 SourceDiagnosticGuards SourceDiagnosticResult SourcePromiseQueryProgram SourcePromiseGuardQueries
 SourceDeferredBase SourceDeferredPromiseTrace SourceDeferredPromiseLookup SourcePromiseArrayHistory SourceWorkerView.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseDiagnosticGuards.
Module Q:=SourcePromiseQueryProgram.
Module B:=SourcePromiseGuardQueries.
Module R:=SourceDiagnosticResult.
Module G:=SourceDiagnosticGuards.
Definition bind A C(first:Q.Program(R.Result A))(next:A->Q.Program(R.Result C)):=
 Q.bind(R.Result A)(R.Result C)first(fun result=>match result with
 |inl error=>Q.ret(R.Result C)(inl error)|inr value=>next value end).
Definition pure A(result:R.Result A):=Q.ret(R.Result A)result.
Definition unresolved location e:Q.Program R.Error:=Q.bind bool R.Error B.strSupport(fun supported=>Q.ret R.Error(
 if negb supported&&CoreLiteralGuards.hasStrLit e then
 R.mkError(mkBlockError Unsupported UnresolvedConstant)(G.text("string literals before the String support declarations"%string))
 else if InductiveBlocks.mentionsAnyConst[sorryAxName]e then
 R.mkError(mkBlockError Unsupported UnresolvedConstant)(G.text("use of the sorryAx axiom in "%string)++location)
 else R.mkError(mkBlockError Invalid UnresolvedConstant)(G.text("unknown constant in "%string)++location))).
Definition resolve location e:Q.Program(R.Result unit):=Q.bind bool(R.Result unit)(B.resolution e)(fun resolved=>
 if resolved then pure unit(R.ret tt)else Q.bind R.Error(R.Result unit)(unresolved location e)(fun error=>pure unit(inl error))).
Definition guard condition kind site message:=pure unit(R.guard condition kind site message).
Definition header cv:Q.Program(R.Result unit):=Q.constant(R.Result unit)(cv_name cv)(fun found=>
 bind unit unit(guard(negb(isSome found))Invalid DuplicateName(G.named("duplicate declaration "%string)cv))(fun _=>
 bind unit unit(guard(negb(Name_mem(cv_name cv)reservedBasisNames))Invalid ReservedName(G.named("reserved basis name "%string)cv))(fun _=>
 bind unit unit(guard(Name_nodup(cv_lparams cv))Invalid DuplicateLevels(G.named("duplicate universe parameters in "%string)cv))(fun _=>
 bind unit unit(guard(looseBVarsBounded 0(cv_type cv))Invalid LooseVariable(G.named("loose bound variable in type of "%string)cv))(fun _=>
 bind unit unit(guard(negb(hasFvar(cv_type cv)))Invalid FreeVariable(G.named("unexpected free variable in type of "%string)cv))(fun _=>
 bind unit unit(guard(allLevelParamsDefined(cv_lparams cv)(cv_type cv))Invalid UndeclaredLevel(G.named("undeclared universe parameter in type of "%string)cv))(fun _=>
 resolve(G.named("type of "%string)cv)(cv_type cv)))))))).
Definition value cv val:Q.Program(R.Result unit):=
 bind unit unit(guard(looseBVarsBounded 0 val)Invalid LooseVariable(G.named("loose bound variable in value of "%string)cv))(fun _=>
 bind unit unit(guard(negb(hasFvar val))Invalid FreeVariable(G.named("unexpected free variable in value of "%string)cv))(fun _=>
 bind unit unit(guard(allLevelParamsDefined(cv_lparams cv)val)Invalid UndeclaredLevel(G.named("undeclared universe parameter in value of "%string)cv))(fun _=>
 resolve(G.named("value of "%string)cv)val))).
Theorem bind_exact A C first next constants tables:
 Q.interpret(R.Result C)(bind A C first next)constants tables=
 R.bind(Q.interpret(R.Result A)first constants tables)(fun x=>Q.interpret(R.Result C)(next x)constants tables).
Proof. unfold bind;rewrite Q.bind_interpret;destruct(Q.interpret(R.Result A)first constants tables);reflexivity. Qed.
Theorem unresolved_exact fe location e:Q.interpret R.Error(unresolved location e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=G.unresolved fe location e.
Proof. unfold unresolved,G.unresolved;rewrite Q.bind_interpret,B.str_exact;reflexivity. Qed.
Theorem resolve_exact fe location e:Q.interpret(R.Result unit)(resolve location e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=G.resolve fe location e.
Proof.
 unfold resolve,G.resolve;rewrite Q.bind_interpret,B.resolution_exact.
 destruct(CachedGuards.CachedGuards.constsResolveFP fe e);[reflexivity|rewrite Q.bind_interpret,unresolved_exact;reflexivity].
Qed.
Theorem header_exact fe cv:Q.interpret(R.Result unit)(header cv)(SourceIndex.find fe)(SourceIndex.rawTable fe)=G.header fe cv.
Proof.
 unfold header,G.header;cbn[Q.interpret];rewrite !bind_exact.
 unfold guard,pure;cbn[Q.interpret];rewrite resolve_exact;reflexivity.
Qed.
Theorem value_exact fe cv val:Q.interpret(R.Result unit)(value cv val)(SourceIndex.find fe)(SourceIndex.rawTable fe)=G.value fe cv val.
Proof. unfold value,G.value;rewrite !bind_exact;unfold guard,pure;cbn[Q.interpret];rewrite resolve_exact;reflexivity. Qed.
Theorem completed_header hash base below cv states events result out:
 Q.Runs hash base below(R.Result unit)(header cv)states events result out->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 G.header(SourceWorkerView.make hash base(SourceDeferredPromiseTrace.snapshot out)below)cv=result.
Proof.
 intros Run Good;rewrite<-header_exact.
 transitivity(Q.interpret(R.Result unit)(header cv)(SourceDeferredBase.find hash base(SourceDeferredPromiseTrace.snapshot out)below)
 (SourceDeferredBase.findTable hash base(SourceDeferredPromiseTrace.snapshot out)below)).
 - apply Q.congruent;[intro;apply SourceWorkerView.find|intro;apply SourceWorkerView.raw].
 - eapply Q.completed;[exact Run|exact Good].
Qed.
End SourcePromiseDiagnosticGuards.
Print Assumptions SourcePromiseDiagnosticGuards.header_exact.
Print Assumptions SourcePromiseDiagnosticGuards.value_exact.
Print Assumptions SourcePromiseDiagnosticGuards.completed_header.
