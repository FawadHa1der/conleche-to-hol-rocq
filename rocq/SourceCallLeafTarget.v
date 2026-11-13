(** Select a fixed returned-class target from the actual executed leaf.
    Ancestor owners come from the original admitted valuation, while
    container targets retain their strict position below the caller. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  StoredLfpDatum StoredContainerCoverage StoredFormerSyntax StoredConstructorReading
  SourceRecursorWitness SourceReturnedClassCoverage SourceTargetClasses SourceMemberCallee SourceAncestorCallee SourceContainerCallee
  SourcePosTree SourceNodeRuns SourceNodeOwners SourceNodeAdmissible NestedFieldLeaf CallLeafReadback SourceCallOriginUnique RestoredTelescopeSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCallLeafTarget.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition Cases ctx ns owner caller p out c prog leaf sub us pre b:Prop:=
  (b=0 /\exists m ty,m<length(ctxNames ctx) /\getAppFn leaf=EFVar(ctxNumParams ctx+m)ty /\
    length(getAppArgs leaf)=nth m(ctxNumIndices ctx)0 /\
    (forall x,In x(getAppArgs leaf)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false) /\
    majorMember(SourceTargetClasses.major out c)=Some m /\InductiveBlocks.recTgtAt p c=m /\
    majorNumParams(SourceTargetClasses.major out c)=length pre /\pre=ctxParams ctx) \/
  (exists v ty h,b=owner v /\nth_error(rev prog)v=Some h /\getAppFn leaf=EFVar(hiAt ctx v)ty /\
    length(getAppArgs leaf)+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h)) /\
    (forall x,In x(getAppArgs leaf)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false) /\
    majorInd(SourceTargetClasses.major out c)=keyName(holeKey h) /\
    majorMember(SourceTargetClasses.major out c)=None /\majorNumParams(SourceTargetClasses.major out c)=length pre /\
    In h(SourceNodeOwners.group ctx(SourceNodeOwners.entry ns b)) /\
    (exists middle,skipn(length prog-v)prog=middle++SourcePosTree.ancestor(SourceNodeOwners.entry ns b))) \/
  (exists np cs ni ty,0<b /\b<=length ns /\
    getAppFn leaf=EConst(majorInd(SourceTargetClasses.major out c))us /\pre=[] /\
    Name_mem(majorInd(SourceTargetClasses.major out c))(ctxNames ctx)=false /\
    nestContainer ctx(majorInd(SourceTargetClasses.major out c))=Some(np,cs) /\
    np<=length(getAppArgs leaf) /\length(getAppArgs leaf)=np+ni /\
    (forall x,In x(skipn np(getAppArgs leaf))->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false) /\
    (forall x,In x(firstn np(getAppArgs leaf))->bvarBound x=0 /\fvarRange x<=hiAt ctx(length prog)) /\
    In(SourceNodeOwners.entry ns b)sub /\SourcePosTree.occurrence(SourceNodeOwners.entry ns b)=prog /\
    SourcePosTree.key(SourceNodeOwners.entry ns b)=mkNestKey(majorInd(SourceTargetClasses.major out c))us(firstn np(getAppArgs leaf)) /\
    nestInstType ctx(hiAt ctx(length prog))(SourcePosTree.key(SourceNodeOwners.entry ns b))=ret(ni,ty) /\
    majorMember(SourceTargetClasses.major out c)=None /\majorNumParams(SourceTargetClasses.major out c)=np /\
    SourcePosTree.depth ns caller<SourcePosTree.depth ns b).
Section Target.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(envI:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover envI ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds envI cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum envI.
Hypothesis separated:forall n cv caps,ctxFind ctx n=Some(CIInd cv caps)->Name_mem n(ctxNames ctx)=false->n<>quotName->
  Forall(fun c=>Name_mem c(ctxNames ctx)=false)(caps_all caps).
Theorem checked:forall ops envC p params ctors rd initial nested table cvs block out g prefix gens,
  checkBlockClasses ops envI p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops envC p nested params table rd initial cvs block out g prefix gens->
  ctxNames ctx=InductiveBlocks.memberNames p->NoDup(ctxNames ctx)->
  ctxNumParams ctx=InductiveBlocks.bs_nP p->length params=ctxNumParams ctx->length(ctxParams ctx)=ctxNumParams ctx->
  (forall n,ctxFind ctx n=Env_find envI n)->
  forall evalValues evalBlocks ns phi base xs root owner G prog sigma,
  Forall(SourceNodeRuns.Runs ops envI ctx)ns->
  SourceNodeAdmissible.Val C M H evalValues envC ctx own evalBlocks ns phi base xs root owner G prog sigma->
  forall caller c leaf sub n us pre fvs i vs,
  caller<S(length ns)->c<length out->NestedFieldLeaf.Leaf ctx prog leaf sub->
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true->
  (forall t,In t sub->In t ns)->
  (forall t,In t sub->caller=0 \/In t(SourcePosTree.forest(SourcePosTree.children(SourceNodeOwners.entry ns caller))))->
  CallLeafReadback.Origin ctx prog leaf n us pre->n=majorInd(SourceTargetClasses.major out c)->
  let major:=SourceTargetClasses.major out c in
  let image:=RestoredTelescopeSyntax.imagesAfter
    (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)vs in
  targetClassMatch ops envC p(map cv_type cvs)(majorOpeners major)(majorLevels major)(majorArgs major)us
    (firstn(majorNumParams major)(pre++map(replaceFVars image)(getAppArgs leaf)))=ret true->
  exists b,SourceReturnedClassCoverage.Related ops envI envC p(map cv_type cvs)ctx out ns c b /\
    Cases ctx ns owner caller p out c prog leaf sub us pre b.
Proof.
  intros ops envC p params ctors rd initial nested table cvs block out g prefix gens classes facts names unique
    parameterCount paramsCount contextCount lookup evalValues evalBlocks ns phi base xs root owner G prog sigma runs admitted
    caller c leaf sub n us pre fvs i vs callerBound calleeBound leafKind occurs included below origin named major image matcher.
  destruct leafKind as[[v[ty[head[low[high[arity free]]]]]]|
    [[v[ty[h[head[low[high[selected[free arity]]]]]]]]|[[name[levels[np[cs[t[head[external[container[enough[free[scopes[inside[occurrence[key[ni[cty[total instantiate]]]]]]]]]]]]]]]]]|impossible]]].
  - pose proof(SourceCallOriginUnique.checked ctx prog leaf n us pre
      (nth(v-ctxNumParams ctx)(ctxNames ctx)NAnon)(map LParam(ctxLps ctx))(ctxParams ctx)
      origin(CallLeafReadback.member_origin ctx prog leaf v ty head low high))as[equal[universes paramsEqual]].
    rewrite equal in named;rewrite universes,paramsEqual in matcher|-*.
    assert(member:v-ctxNumParams ctx<length(ctxNames ctx))by(unfold hiAt in high;lia).
    destruct(SourceMemberCallee.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts ctx names unique
      parameterCount paramsCount c(v-ctxNumParams ctx)ns calleeBound member(eq_sym named))
      as[ownMember[target[count[args related]]]].
    exists 0;split;[exact related|left;split;[reflexivity|exists(v-ctxNumParams ctx),ty]].
    split;[exact member|split;[replace(ctxNumParams ctx+(v-ctxNumParams ctx))with v by lia;exact head|]].
    assert(countPrefix:majorNumParams(SourceTargetClasses.major out c)=length(ctxParams ctx))by(rewrite contextCount;exact count).
    exact(conj arity(conj free(conj ownMember(conj target(conj countPrefix eq_refl))))).
  - pose proof(SourceCallOriginUnique.checked ctx prog leaf n us pre(keyName(holeKey h))(keyLevels(holeKey h))
      (map(replaceFVars(nestHoleImg ctx(skipn(length prog-(v-hiAt ctx 0))prog)))(keyArgs(holeKey h)))
      origin(CallLeafReadback.frame_origin ctx prog leaf v ty h head low high selected))as[equal[universes paramsEqual]].
    rewrite equal in named;rewrite universes,paramsEqual in matcher|-*.
    destruct(SourceNodeAdmissible.nested C M H evalValues envC ctx own evalBlocks ns phi base xs root owner G prog sigma admitted
      (v-hiAt ctx 0)h selected)as[positive[bounded[member[suffix rest]]]].
    pose proof(proj1(Forall_forall _ _)runs(SourceNodeOwners.entry ns(owner(v-hiAt ctx 0)))
      (SourceNodeOwners.entry_in ns _ positive bounded))as run.
    destruct(SourceAncestorCallee.checked C M H envI ctx cval own presentations cover syntax readings separated
      ops envC p params ctors rd initial nested table cvs block out g prefix gens classes facts names c calleeBound ns
      (owner(v-hiAt ctx 0))prog(v-hiAt ctx 0)h positive bounded run member selected suffix(eq_sym named)
      (map(replaceFVars image)(getAppArgs leaf))matcher)as[outside[count related]].
    exists(owner(v-hiAt ctx 0));split;[exact related|right;left;exists(v-hiAt ctx 0),ty,h].
    split;[reflexivity|split;[exact selected|split]].
    + replace(hiAt ctx(v-hiAt ctx 0))with v by(unfold hiAt in *;lia);exact head.
    + exact(conj arity(conj free(conj(eq_sym named)(conj outside(conj count(conj member suffix)))))).
  - pose proof(SourceCallOriginUnique.checked ctx prog leaf n us pre name levels[]origin
      (CallLeafReadback.container_origin ctx prog leaf name levels head))as[equal[universes paramsEqual]].
    rewrite equal in named;rewrite universes,paramsEqual in matcher|-*.
    pose proof(proj1(Forall_forall _ _)runs t(included t inside))as run.
    assert(scoped:Forall(fun e=>fvarRange e<=hiAt ctx(length prog))(firstn np(getAppArgs leaf))).
    { apply Forall_forall;intros x member;exact(proj2(scopes x member)). }
    destruct(SourceContainerCallee.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts ctx names lookup c calleeBound
      ns t(included t inside)run prog name levels np cs(getAppArgs leaf)fvs i vs occurrence key(eq_sym named)
      external container scoped matcher)as[b[positive[bounded[entry[outside[count[related deeper]]]]]]].
    exists b;split;[exact related|right;right;exists np,cs,ni,cty].
    rewrite <-named,entry.
    split;[exact positive|split;[exact bounded|split;[exact head|split;[reflexivity|]]]].
    split;[exact external|split;[exact container|split;[exact enough|split;[exact total|]]]].
    split;[exact free|split;[exact scopes|split;[exact inside|split;[exact occurrence|split;[exact key|]]]]].
    split;[rewrite key;exact instantiate|split;[exact outside|split;[exact count|exact(deeper caller callerBound(below t inside))]]].
  - rewrite impossible in occurs;discriminate.
Qed.
End Target.
End SourceCallLeafTarget.
Print Assumptions SourceCallLeafTarget.checked.
