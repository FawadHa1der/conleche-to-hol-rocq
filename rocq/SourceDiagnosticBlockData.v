(** Source diagnostic payloads for pure nested-container lookup and
    context construction, including the actual first offending constructor. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity
 SourceDiagnosticResult DisplayName ScanTypes.
Import ListNotations BlockInstallation BlockPositivity.
Unset Implicit Arguments.
Module SourceDiagnosticBlockData.
Module R:=SourceDiagnosticResult.
Module P:=BlockPositivity.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Definition ret{A}(x:A):=R.ret x.
Definition guard:=R.guard.
Definition unwrap{A}kind site msg(o:option A):R.Result A:=match o with Some x=>R.ret x|None=>R.fail kind site msg end.
Definition liftFueled site(o:option bool):=unwrap Exhausted site(text("resource limit: fuel exhausted: level comparison"%string))o.
Declare Scope diagnostic_data_scope.
Delimit Scope diagnostic_data_scope with dd.
Notation "x <- a ;; b" := (R.bind a(fun x=>b))(at level 100,a at next level,right associativity):diagnostic_data_scope.
Notation "a ;; b" := (R.bind a(fun _=>b))(at level 100,right associativity):diagnostic_data_scope.
Local Open Scope diagnostic_data_scope.
Definition nestInstType ctx hi key : R.Result (nat * Expr) :=
  cv <- unwrap Internal MissingContainer(text("nested positivity: container vanished"%string)) (match ctxFind ctx (keyName key) with Some (CIInd cv _) => Some cv | _ => None end) ;;
  guard (List.length (keyLevels key) =? List.length (cv_lparams cv)) Invalid ContainerLevels(text("nested positivity: incorrect number of universe levels for a nested inductive datatype (official: incorrect number of universe levels)"%string)) ;;
  guard (isSome (B.stripPis (List.length (keyArgs key)) (cv_type cv))) Invalid ContainerParameters(text("nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)"%string)) ;;
  ty <- unwrap Invalid ContainerParameters(text("nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)"%string)) (instPisWith (keyArgs key) (instantiateLevels (cv_lparams cv) (keyLevels key) (cv_type cv))) ;;
  s <- unwrap Invalid ContainerSort(text("nested positivity: invalid nested inductive datatype, its type is not a telescope ending in a sort (official: type expected)"%string)) (match snd (B.piBinders ty) with ESort s => Some s | _ => None end) ;;
  guard (negb (existsb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi) (fst (B.piBinders ty)))) Invalid ContainerIndex(text("nested positivity: a container's index telescope mentions the block (official: unknown constant)"%string)) ;;
  ok <- liftFueled UniverseMismatch (UniverseCompare.isEquiv s (ctxSort ctx)) ;;
  guard ok Invalid UniverseMismatch(text("nested positivity: mutually inductive types must live in the same universe"%string)) ;; ret (List.length (fst (B.piBinders ty)),ty).
Fixpoint nestGroupCtors ctx np cs : R.Result (list (ConstantVal * nat)) :=
  match cs with [] => ret [] | c::cs =>
    q <- unwrap Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) (nestContainer ctx c) ;;
    guard ((fst q =? np) || (List.length (snd q) =? 0)) Invalid ContainerParameters(text("nested positivity: number of parameters mismatch in inductive datatype declaration (a container's group)"%string)) ;;
    rest <- nestGroupCtors ctx np cs ;; ret (snd q ++ rest) end.
Fixpoint nestGrowGroup ctx hi us ds cs grp : R.Result (list (Name * Expr)) :=
  match cs with [] => ret grp | c::cs =>
    q <- nestInstType ctx hi (mkNestKey c us ds) ;; nestGrowGroup ctx hi us ds cs (grp++[(c,snd q)]) end.
Definition blockNestCtx p cvs find : R.Result (NestCtx * list Expr) :=
  cv0 <- unwrap Internal NoFormer(text("direct rec: no type former"%string)) (hd_error cvs) ;;
  pq <- unwrap Internal FormerTelescope(text("direct rec: type former telescope"%string)) (openPisAtFvars (B.bs_nP p) (cv_type cv0) 0) ;;
  let ctx := mkNestCtx (B.memberNames p) (B.blockLps p) (B.bs_nP p) (B.nIdxs p) (fst pq) (B.bs_resSort p) find in
  holes <- unwrap Internal MissingHole(text("direct rec: a member is not a stored former"%string)) (nestHoles ctx) ;; ret (ctx,holes).

Fixpoint firstBad ctx(cs:list(ConstantVal*nat)):=match cs with
 |[]=>None|c::rest=>if P.nestUniformOk ctx(fst c)then firstBad ctx rest else Some c end.
Fixpoint firstBadGroup ctx(css:list(list(ConstantVal*nat))):=match css with
 |[]=>None|cs::rest=>match firstBad ctx cs with Some c=>Some c|None=>firstBadGroup ctx rest end end.
Definition nestUniform ctx css:R.Result unit:=match firstBadGroup ctx css with
 |Some c=>R.fail Invalid UniformOccurrence
 (text("invalid occurrence of a datatype being declared in the type of "%string)++DisplayName.render(cv_name(fst c))++
 text(": it must be applied to the parameters and universe levels of the mutual declaration"%string))
 |None=>R.ret tt end.
Lemma unwrap_erasure A kind site msg(o:option A):R.erase(unwrap kind site msg o)=BlockInstallation.unwrap kind site o.
Proof. destruct o;reflexivity. Qed.
Lemma fueled_erasure site o:R.erase(liftFueled site o)=BlockInstallation.liftFueled site o.
Proof. apply unwrap_erasure. Qed.
Lemma bind_erasure A B(a:R.Result A)(b:BlockInstallation.Result A)(f:A->R.Result B)(g:A->BlockInstallation.Result B):
 R.erase a=b->(forall x,R.erase(f x)=g x)->R.erase(R.bind a f)=BlockInstallation.bind b g.
Proof. intros E F;rewrite R.erase_bind,E;destruct b;[reflexivity|apply F]. Qed.
Theorem instType_erasure ctx hi key:R.erase(nestInstType ctx hi key)=P.nestInstType ctx hi key.
Proof.
 unfold nestInstType,P.nestInstType,guard;
 repeat(apply bind_erasure;[first[apply unwrap_erasure|apply R.erase_guard|apply fueled_erasure]|intro]);reflexivity.
Qed.
Theorem groupCtors_erasure ctx np cs:R.erase(nestGroupCtors ctx np cs)=P.nestGroupCtors ctx np cs.
Proof.
 induction cs;[reflexivity|].
 cbn[nestGroupCtors P.nestGroupCtors];apply bind_erasure;[apply unwrap_erasure|intro].
 apply bind_erasure;[apply R.erase_guard|intro].
 apply bind_erasure;[exact IHcs|intro;reflexivity].
Qed.

Theorem growGroup_erasure ctx hi us ds cs:forall grp,R.erase(nestGrowGroup ctx hi us ds cs grp)=P.nestGrowGroup ctx hi us ds cs grp.
Proof.
 induction cs;intro grp;[reflexivity|].
 cbn[nestGrowGroup P.nestGrowGroup];apply bind_erasure;[apply instType_erasure|intro;apply IHcs].
Qed.
Theorem context_erasure p cvs find:R.erase(blockNestCtx p cvs find)=P.blockNestCtx p cvs find.
Proof. unfold blockNestCtx,P.blockNestCtx;do 3(apply bind_erasure;[apply unwrap_erasure|intro]);reflexivity. Qed.
Lemma firstBad_test ctx cs:negb(isSome(firstBad ctx cs))=forallb(fun c=>P.nestUniformOk ctx(fst c))cs.
Proof.
 induction cs;[reflexivity|].
 cbn[firstBad forallb];destruct(P.nestUniformOk ctx(fst a));[exact IHcs|reflexivity].
Qed.
Lemma firstBadGroup_test ctx css:negb(isSome(firstBadGroup ctx css))=forallb(forallb(fun c=>P.nestUniformOk ctx(fst c)))css.
Proof.
 induction css;[reflexivity|].
 cbn[firstBadGroup forallb];rewrite <-firstBad_test;destruct(firstBad ctx a);[reflexivity|exact IHcss].
Qed.
Theorem uniform_erasure ctx css:R.erase(nestUniform ctx css)=P.nestUniform ctx css.
Proof.
 unfold nestUniform,P.nestUniform;rewrite <-firstBadGroup_test;destruct(firstBadGroup ctx css);reflexivity.
Qed.
End SourceDiagnosticBlockData.
Print Assumptions SourceDiagnosticBlockData.growGroup_erasure.
Print Assumptions SourceDiagnosticBlockData.uniform_erasure.
