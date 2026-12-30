(** Reachability, successful reading and a well-formed declarative
    predecessor do not suffice for ordinary admission. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import PrefixMatchRead PrefixMatchReplay PrefixMatch
  PrefixMatchBridge MotiveDeclHistory.
From Grove Require SelectorLocal SelectorPublic SelectorReplay.
From FibreCheck Require Import Origin.
From Reach Require Import Positive Probe Read Separate Boundary.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem failed : ~ realizable output.
Proof. exact (fun ok => impossible (necessary ok)). Qed.

Theorem counterexample :
  reachable base /\ scan base = Some trace /\ VEnvDeclsWF trace model /\
  check_declarations 12 base [request] = Accept output /\
  scan (firstn 1 output) = Some [fresh] /\ reachable output /\
  scan output = Some (fresh :: trace) /\
  (exists E, rebuild output = Some E /\ corresponds output E) /\
  ~ SelectorLocal.obligation model fresh /\
  ~ realizable output /\ ~ certifiable output.
Proof.
  destruct base_read as (p&_&built&_).
  destruct decoded as (_&_&read&q).
  exact (conj reachable_base (conj p (conj Positive.history (conj accepted
    (conj read (conj reachable_output (conj q (conj
      (SelectorReplay.structural built accepted q)
      (conj impossible (conj failed (fun h => failed (realize h)))))))))))).
Qed.

Definition preserves := forall env tr E fuel rs out extra,
  reachable env -> certified env tr E ->
  check_declarations fuel env rs = Accept out ->
  scan (firstn (length rs) out) = Some extra -> realizable out.

Theorem exact_premise : certifiable base <-> DefEqInjectivity model.
Proof.
  split.
  - intros (tr&E&st). pose proof (parsed st) as p. rewrite (proj1 base_read) in p.
    injection p as <-. pose proof (PrefixMatchReplay.unique (PrefixMatchBridge.history st) Positive.history) as eq.
    now rewrite <- eq; exact (safe st).
  - intro inj. exists trace,model. exact (Build_certified (proj1 base_read) Positive.history inj).
Qed.

Theorem conditional : DefEqInjectivity model -> ~preserves.
Proof.
  intros inj sound. destruct (proj2 exact_premise inj) as (tr&E&st).
  exact (failed (sound _ _ _ _ _ _ _ reachable_base st accepted (proj1 (proj2 (proj2 decoded))))).
Qed.

(** No simultaneous theorem can certify all generated, readable prefixes
    and validate every ordinary extension of such certificates. *)
Theorem incompatible :
  ~ ((forall ds, reachable ds -> realizable ds -> certifiable ds) /\ preserves).
Proof.
  intros [complete sound]. exact (conditional (proj1 exact_premise
    (complete base reachable_base (proj1 (proj2 base_read)))) sound).
Qed.

(** Any continuation by either API preserves failure, even at new fuels. *)
Inductive later : environment -> Prop :=
| now : later output
| batch f prior rs out : later prior ->
    check_declarations f prior rs = Accept out -> later out
| family f prior ts cs rs out : later prior ->
    admit_inductive f prior ts cs rs = Accept out -> later out.

Theorem permanent ds : later ds -> reachable ds /\ ~realizable ds.
Proof.
  induction 1 as [|f prior rs out _ [old bad] go|f prior ts cs rs out _ [old bad] go].
  - exact (conj reachable_output failed).
  - split; [exact (Origin.ordinary old go)|]. intros (tr&E&p&hist).
    destruct (SelectorPublic.rows go) as (ds&->&_&ws).
    destruct (@SelectorReplay.previous prior ds ws tr p) as (us&q&back).
    destruct (back E hist) as [A valid]. apply bad. now exists us,A.
  - split; [exact (Origin.inductive old go)|]. intros (tr&E&p&hist).
    destruct (Generated.generated_only go) as (d&tail&i&specs&ds&_&_&_&gen&_&->).
    destruct (cut gen p) as (_&_&v&us&_&q&->).
    inversion hist as [|A E' h t step rest]; subst. apply bad. now exists us,A.
Qed.

Print Assumptions failed.
Print Assumptions counterexample.
Print Assumptions exact_premise.
Print Assumptions conditional.
Print Assumptions incompatible.
Print Assumptions permanent.
