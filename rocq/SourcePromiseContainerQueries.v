(** Exact nested-container reads, including filtered constructor lookup
    and source short-circuit hole traversal. Native empty constructor
    lists retain their actual parameter counts. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockPositivity SourcePromiseQueryProgram SourcePromiseBlockContext.
Import ListNotations BlockPositivity.
Unset Implicit Arguments.
Module SourcePromiseContainerQueries.
Module Q:=SourcePromiseQueryProgram.
Module C:=SourcePromiseBlockContext.
Module B:=InductiveBlocks.
Module P:=BlockPositivity.
Fixpoint entries c names:Q.Program(list B.RawCtor):=match names with
 |[]=>Q.ret(list B.RawCtor)[]
 |n::rest=>Q.constant(list B.RawCtor)n(fun found=>
   Q.bind(list B.RawCtor)(list B.RawCtor)(entries c rest)(fun tail=>
   Q.ret(list B.RawCtor)(match P.optionBind found(P.nestCtorEntry c)with Some value=>value::tail|None=>tail end)))end.
Definition container c:Q.Program(option(nat*list(ConstantVal*nat))):=
 Q.constant _ c(fun found=>match found with
 |Some(CIInd _ caps)=>Q.bind(list B.RawCtor)_(entries c(caps_ctors caps))(fun cs=>Q.ret _
   (match cs with []=>Some(caps_nparams caps,[])|(_, (np,_))::_=>Some(np,map(fun c=>(fst c,snd(snd c)))cs)end))
 |_=>Q.ret _ None end).
Definition frameMates c:Q.Program(list Name):=Q.constant _ c(fun found=>Q.ret _
 (filter(fun n=>negb(Name_eqb n c))(P.eraseNameDups(match found with Some(CIInd _ caps)=>caps_all caps|_=>[]end)))).
Definition arity c:Q.Program nat:=Q.constant _ c(fun found=>Q.ret _
 (match found with Some(CIInd cv _)=>length(fst(B.piBinders(cv_type cv)))|_=>0 end)).
Fixpoint optionMap{A E}(f:A->Q.Program(option E))xs:Q.Program(option(list E)):=match xs with
 |[]=>Q.ret _ (Some [])|x::rest=>Q.bind(option E)_(f x)(fun first=>match first with
 |None=>Q.ret _ None|Some value=>Q.bind(option(list E))_(optionMap f rest)(fun tail=>Q.ret _ (option_map(cons value)tail))end)end.
Definition hole ctx mm:Q.Program(option Expr):=Q.constant _ (nth mm(C.ctxNames ctx)NAnon)(fun found=>Q.ret _
 (match found with Some(CIInd cv _)=>option_map(EFVar(C.ctxNumParams ctx+mm))(P.instPisWith(C.ctxParams ctx)(cv_type cv))|_=>None end)).
Definition holes ctx:=optionMap(hole ctx)(seq 0(length(C.ctxNames ctx))).
Theorem entries_exact c names constants tables:Q.interpret _ (entries c names)constants tables=
 P.filterMap(fun n=>P.optionBind(constants n)(P.nestCtorEntry c))names.
Proof.
 induction names;[reflexivity|cbn[entries Q.interpret P.filterMap];rewrite Q.bind_interpret,IHnames].
 destruct(P.optionBind(constants a)(P.nestCtorEntry c));reflexivity.
Qed.
Theorem container_exact ctx constants tables c:Q.interpret _ (container c)constants tables=P.nestContainer(C.realize ctx constants)c.
Proof.
 unfold container,P.nestContainer;cbn[Q.interpret C.realize P.ctxFind].
 destruct(constants c)as[ci|];[destruct ci|];try reflexivity.
 rewrite Q.bind_interpret,entries_exact;reflexivity.
Qed.
Theorem mates_exact ctx constants tables c:Q.interpret _ (frameMates c)constants tables=P.nestFrameMates(C.realize ctx constants)c.
Proof. reflexivity. Qed.
Theorem arity_exact ctx constants tables c:Q.interpret _ (arity c)constants tables=P.nestArity(C.realize ctx constants)c.
Proof. reflexivity. Qed.
Theorem option_map_exact A E(f:A->Q.Program(option E))(g:A->option E)xs constants tables:
 (forall x,Q.interpret _ (f x)constants tables=g x)->
 Q.interpret _ (optionMap f xs)constants tables=P.optionMapM g xs.
Proof.
 intro Exact;induction xs;[reflexivity|cbn[optionMap P.optionMapM];rewrite Q.bind_interpret,Exact].
 destruct(g a);[rewrite Q.bind_interpret,IHxs;reflexivity|reflexivity].
Qed.
Theorem holes_exact ctx constants tables:Q.interpret _ (holes ctx)constants tables=P.nestHoles(C.realize ctx constants).
Proof. unfold holes,P.nestHoles;apply option_map_exact;intro;reflexivity. Qed.
End SourcePromiseContainerQueries.
Print Assumptions SourcePromiseContainerQueries.container_exact.
Print Assumptions SourcePromiseContainerQueries.holes_exact.
