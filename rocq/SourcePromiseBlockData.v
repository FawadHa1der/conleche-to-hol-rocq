(** Deferred nested-container data checks preserve the complete
    source diagnostics. Returned contexts contain finite block data;
    lookup interpretation is supplied only by the correctness theorem. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity SourceIndex
 SourceDiagnosticResult SourceDiagnosticBlockData SourcePromiseQueryProgram SourcePromiseResult
 SourcePromiseBlockContext SourcePromiseContainerQueries ScanTypes.
Import ListNotations BlockInstallation BlockPositivity.
Unset Implicit Arguments.
Module SourcePromiseBlockData.
Module Q:=SourcePromiseQueryProgram.
Module R:=SourceDiagnosticResult.
Module P:=SourcePromiseResult.
Module C:=SourcePromiseBlockContext.
Module N:=SourcePromiseContainerQueries.
Module D:=SourceDiagnosticBlockData.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Declare Scope promise_data_pure_scope.
Notation "x <- a ;; b" := (R.bind a(fun x=>b))(at level 100,a at next level,right associativity):promise_data_pure_scope.
Notation "a ;; b" := (R.bind a(fun _=>b))(at level 100,right associativity):promise_data_pure_scope.
Local Open Scope promise_data_pure_scope.
Definition instBody ctx hi key(found:option ConstantInfo) : R.Result (nat * Expr) :=
  cv <- D.unwrap Internal MissingContainer(text("nested positivity: container vanished"%string)) (match found with Some (CIInd cv _) => Some cv | _ => None end) ;;
  R.guard (List.length (keyLevels key) =? List.length (cv_lparams cv)) Invalid ContainerLevels(text("nested positivity: incorrect number of universe levels for a nested inductive datatype (official: incorrect number of universe levels)"%string)) ;;
  R.guard (isSome (B.stripPis (List.length (keyArgs key)) (cv_type cv))) Invalid ContainerParameters(text("nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)"%string)) ;;
  ty <- D.unwrap Invalid ContainerParameters(text("nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)"%string)) (instPisWith (keyArgs key) (instantiateLevels (cv_lparams cv) (keyLevels key) (cv_type cv))) ;;
  s <- D.unwrap Invalid ContainerSort(text("nested positivity: invalid nested inductive datatype, its type is not a telescope ending in a sort (official: type expected)"%string)) (match snd (B.piBinders ty) with ESort s => Some s | _ => None end) ;;
  R.guard (negb (existsb (nestOcc (C.ctxNames ctx) (C.ctxNumParams ctx) hi) (fst (B.piBinders ty)))) Invalid ContainerIndex(text("nested positivity: a container's index telescope mentions the block (official: unknown constant)"%string)) ;;
  ok <- D.liftFueled UniverseMismatch (UniverseCompare.isEquiv s (C.ctxSort ctx)) ;;
  R.guard ok Invalid UniverseMismatch(text("nested positivity: mutually inductive types must live in the same universe"%string)) ;; R.ret (List.length (fst (B.piBinders ty)),ty).
Local Close Scope promise_data_pure_scope.
Definition nestInstType ctx hi key:=Q.constant _ (keyName key)(fun found=>Q.ret _ (instBody ctx hi key found)).
Definition unwrap{A}kind site msg(program:Q.Program(option A)):P.Program A:=
 P.read program(fun found=>P.pure(D.unwrap kind site msg found)).
Definition guard condition kind site msg:=P.pure(R.guard condition kind site msg).
Declare Scope promise_data_scope.
Delimit Scope promise_data_scope with pd.
Notation "x <- a ;; b" := (P.bind a(fun x=>b))(at level 100,a at next level,right associativity):promise_data_scope.
Notation "a ;; b" := (P.bind a(fun _=>b))(at level 100,right associativity):promise_data_scope.
Local Open Scope promise_data_scope.
Fixpoint nestGroupCtors np cs:P.Program(list(ConstantVal*nat)):=match cs with
 |[]=>P.ret []|c::cs=>
 q<-unwrap Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string))(N.container c);;
 guard((fst q=?np)||(List.length(snd q)=?0))Invalid ContainerParameters(text("nested positivity: number of parameters mismatch in inductive datatype declaration (a container's group)"%string));;
 rest<-nestGroupCtors np cs;;P.ret(snd q++rest)end.
Fixpoint nestGrowGroup ctx hi us ds cs grp:P.Program(list(Name*Expr)):=match cs with
 |[]=>P.ret grp|c::cs=>q<-nestInstType ctx hi(mkNestKey c us ds);;nestGrowGroup ctx hi us ds cs(grp++[(c,snd q)])end.
Definition blockNestCtx p cvs:P.Program(C.Context*list Expr):=
 cv0<-P.pure(D.unwrap Internal NoFormer(text("direct rec: no type former"%string))(hd_error cvs));;
 pq<-P.pure(D.unwrap Internal FormerTelescope(text("direct rec: type former telescope"%string))(openPisAtFvars(B.bs_nP p)(cv_type cv0)0));;
 let ctx:=C.mkContext(B.memberNames p)(B.blockLps p)(B.bs_nP p)(B.nIdxs p)(fst pq)(B.bs_resSort p)in
 holes<-unwrap Internal MissingHole(text("direct rec: a member is not a stored former"%string))(N.holes ctx);;P.ret(ctx,holes).
Theorem unwrap_same A fe kind site msg(program:Q.Program(option A))found:
 Q.interpret _ program(SourceIndex.find fe)(SourceIndex.rawTable fe)=found->
 P.Same fe(unwrap kind site msg program)(D.unwrap kind site msg found).
Proof. intro Exact;unfold unwrap;apply(P.read_same _ _ fe program found
 (fun value=>P.pure(D.unwrap kind site msg value))(fun value=>D.unwrap kind site msg value));[exact Exact|intro;reflexivity]. Qed.
Theorem inst_same fe ctx hi key:P.Same fe(nestInstType ctx hi key)(D.nestInstType(C.realize ctx(SourceIndex.find fe))hi key).
Proof. reflexivity. Qed.
Theorem group_same fe ctx np cs:P.Same fe(nestGroupCtors np cs)(D.nestGroupCtors(C.realize ctx(SourceIndex.find fe))np cs).
Proof.
 induction cs;[reflexivity|cbn[nestGroupCtors D.nestGroupCtors]].
 apply P.bind_same;[apply unwrap_same;apply N.container_exact|intro].
 apply P.bind_same;[reflexivity|intro].
 apply P.bind_same;[exact IHcs|intro;reflexivity].
Qed.
Theorem grow_same fe ctx hi us ds cs:forall grp,P.Same fe(nestGrowGroup ctx hi us ds cs grp)
 (D.nestGrowGroup(C.realize ctx(SourceIndex.find fe))hi us ds cs grp).
Proof.
 induction cs;intro grp;[reflexivity|cbn[nestGrowGroup D.nestGrowGroup]].
 apply P.bind_same;[apply inst_same|intro;apply IHcs].
Qed.
Definition interpreted fe(pair:C.Context*list Expr):=(C.realize(fst pair)(SourceIndex.find fe),snd pair).
Theorem context_same fe p cvs:P.Mapped _ _ fe(interpreted fe)(blockNestCtx p cvs)(D.blockNestCtx p cvs(SourceIndex.find fe)).
Proof.
 unfold blockNestCtx,D.blockNestCtx.
 apply P.bind_mapped;[reflexivity|intro].
 apply P.bind_mapped;[reflexivity|intro].
 apply P.bind_mapped;[apply unwrap_same;apply N.holes_exact|intro;reflexivity].
Qed.
End SourcePromiseBlockData.
Print Assumptions SourcePromiseBlockData.group_same.
Print Assumptions SourcePromiseBlockData.context_same.
