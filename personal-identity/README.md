**English** | [Italiano](README.it.md)

# Personal identity - Locke's consciousness, Reid's brave officer and the chain of memories

Status of the analysis: depth 3: 3 rows (criteria met on their own, of 3 rows: every premise sourced 3, objections and replies 3, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. Lean: `Proofs/PersonalIdentity/Locke.lean`, one block per row
(A0153-A0155); each row has a standalone snippet `personal-identity/snippets/<id>.lean` and a negative
control `personal-identity/controls/<id>_control.lean`.

Core Lean 4 only (version pinned in `lean-toolchain`). Method guide v8. Search level: 1 (each source
below was opened). Locke's chapter from section 6 on, Reid's passage on the officer with the replies that follow it, Butler's
dissertation and pages 340-346 of Grice were read whole; of the encyclopedia entry, section 4 and the opening of
section 5.

Locke asks what makes someone the same person at two times, and answers: not the same substance, and not the
same living body, but the same consciousness. Reid replies with a story in which this answer gives two opposite
results about one general. The rows below separate Locke's answer, the facts of the story and the logical step
Reid uses; then the amendment that lets memories overlap; then Locke's own distinction between the same person
and the same man. A verdict says what follows from which premises; it never says which side is right.

## How to read this page

- `SP1`, `SP2`, `SP3`: the theorems of A0153, A0154 and A0155, in page order. F-numbers are sources.
- "Stage": a person or a living man as he is at one time (the boy, the officer, the general). "x is the same person as
  y" is always said of a later x and an earlier y, or of one stage and itself.
- "Conscious of": "x is conscious of the actions of y" (`Conscious x y`) is short for "x is, or can become,
  conscious of them", after Locke's "CAN join itself" (section 17).
- VALID means "follows from the premises", not "true". INCONSISTENT means that the claims together imply
  False; it does not say which one has to go. CONSISTENT means that a model makes them all true
  together; it does not say that they are true.
- `[Locke's premise]`, `[Reid's premise]`, `[Grice's premise]`, `[definition]`: the holder or the kind
  of a premise, in the comments of the snippets. `[fact, stipulated]`: a fact the story assumes, not
  asserted by this page.
- RECONSTRUCTED: added by this page so that the argument follows; no source states it in those words.
  A verdict that rests on such a premise carries the mark `+`.
- A witness is a model in which all the premises of a VALID theorem hold together, so that the verdict
  does not rest on premises that contradict each other.
- "Man" is Locke's word for a human being, the living creature.

## The premise sets

| id | argument | verdict (Lean) | premise that decides |
|----|----------|----------------|----------------------|
| A0153 | Reid 1785, essay III, chapter 6, objection to Locke's criterion of personal identity: the officer is conscious of the boy's flogging, the general of the officer's deed and not of the flogging | VALID: the general is the same person as the boy (`SP1_general_is_boy`); VALID: the general is not the same person as the boy (`SP1_general_is_not_boy`); INCONSISTENT: Locke's criterion in both directions, Reid's step and the three facts (`SP1_brave_officer`); CONSISTENT: the three facts with the first half of the criterion and transitivity (`SP1_facts_model`), and every set got by leaving out one of the six premises (`SP1_facts_model`, `SP1_no_transitivity_model`, `SP1_no_reaches_model`, `SP1_two_facts_models`) | none alone: each of the six is needed for the contradiction, and the verdict does not choose among them |
| A0154 | Grice 1941, first version of his analysis, later amended (his "preliminary shot"), as an answer to Reid's objection: the same person is whoever is linked by a chain of overlapping memories, not only by a direct one | VALID: the general is the same person as the boy, whether or not he remembers the flogging (`SP2_general_is_boy_by_chain`); VALID: transitivity follows from the chain criterion (`SP2_transitivity_follows`); VALID: on the chain criterion and the facts of the story, the thesis that someone is the same person only as far as direct consciousness reaches is false (`SP2_direct_limit_fails`); VALID: nobody else is the same person as a sleeper whom no stage recalls (`SP2_unrecalled_stage`); CONSISTENT: the chain criterion with the three facts (`SP2_chain_model`) and with one night's sleep (`SP2_night_model`) | `chainReaches`, that whoever is linked by a chain of memories is the same person; for the sleeper its converse, `chainNoFurther` |
| A0155 | Locke, Essay II.xxvii.15 and 20, same person and same man: the prince in the cobbler's body, and Locke's answer to the objection from lost memory | VALID: the one who wakes in the cobbler's body is the same person as the prince and not the same man, mark `+` (`SP3_prince_in_cobbler`); VALID: one who has lost the memory of an action is the same man and not the same person as the one who did it, mark `+` (`SP3_same_man_other_person`); INCONSISTENT: the presumption that the same man is the same person, with Locke's two accounts and one lost memory, mark `+` (`SP3_presumption`); CONSISTENT: both accounts, in both directions, with the exchange (`SP3_exchange_model`) | the two accounts together: the same man by the same continued life, the same person by the same consciousness |

### Premises in words and their sources

Section numbers of Locke's chapter are those of the 1741 and 1905 editions; the Project Gutenberg text, from
which the words are quoted, splits section 2 in two (its 2 and 3) and section 8 in two (its 9 and 10): its
numbers are one higher for sections 3 to 7 and two higher from section 9 on.

- **Locke's criterion (A0153, A0155)**: Locke, Essay II.xxvii (F0184). `reaches` is section 16: "whatever has
  the consciousness of present and past actions, is the same person to whom they both belong". Section 17 has
  both halves: "That with which the consciousness of this present thinking thing CAN join itself, makes the same
  person, and is one self with it, and with nothing else"; the self owns the actions of that thing "as far as
  that consciousness reaches, and no further". `noFurther` is also section 21: "it is impossible to make
  personal identity to consist in anything but consciousness; or reach any further than that does". Both halves
  are in section 9 too: "as far as this consciousness can be extended backwards to any past action or thought,
  so far reaches the identity of that person". Locke speaks of what consciousness *can* reach, here and in
  section 10 ("as far as any intelligent being CAN repeat the idea of any past action"), so `Conscious` is read
  "is, or can become, conscious of".
- **The facts under that reading (A0153-A0155)**: each one still holds. Whoever is conscious of an action can
  be, so `officerRecalls`, `generalRecalls` and `carries` hold. Reid's general "had absolutely lost the
  consciousness of his flogging": this page reads "absolutely lost" as "cannot become conscious of it again",
  which is `forgotten`; if he could, the story would be no case against Locke. In section 20 the memory is lost
  "beyond a possibility of retrieving", and of the dreamless sleep F0187 says that there is no time when you
  "could recall" it. That the one after the exchange cannot become conscious of the cobbler's actions is set by
  this page, in the model `SP3_exchange_model` only.
- **Reid's step (A0153)**: Reid 1785 (F0185) goes from the two steps to "the general is the same person with him
  who was flogged at school" with the words "if there be any truth in logic". This is `reidStep`, the single
  step from general to officer to boy; the general law, that "same person" is transitive, is not needed for the
  contradiction. Reid does not say that Locke states the step, and the sections of Locke's chapter read here do
  not state it. The encyclopedia entry (F0187) does not treat it as one more premise that may be given up:
  "Identity is transitive; memory continuity is not".
- **The three facts (A0153, A0154)**: Reid 1785 (F0185): "when he took the standard, he was conscious of
  his having been flogged at school, and that when made a general he was conscious of his taking the
  standard, but had absolutely lost the consciousness of his flogging". Reid asks only that this
  "must be admitted to be possible". These are `officerRecalls`, `generalRecalls` and `forgotten`.
- **The chain (A0154)**: Grice 1941 (F0188), first version of his analysis, his "preliminary shot": "in a series
  of total temporary states belonging to one person, every t.t.s. which is a member of that series will contain
  as an element a memory of some experience which is an element in the temporally preceding member of the
  series; in a series of total temporary states not belonging to one person this will not be the case". A total
  temporary state is made of all the experiences a person has at one time. Both halves are restated here for
  stages. The second gives `chainReaches`: if stages not of one person are never so linked, stages so linked are
  of one person. The first gives `chainNoFurther`: stages of one person are so linked. It concerns a member and
  the one before it, so `chainNoFurther` asks for a chain only between two distinct stages: x is y itself, or a
  chain leads from x back to y. Grice says of this version that "the paradox about the officer will not arise",
  and then amends it (see "What core Lean cannot express faithfully"). The encyclopedia entry (F0187) reports
  the same move as a switch "from direct to indirect memory connections", with a student, a lawyer and an old
  woman.
- **The sleeper (A0154)**: `unrecalled` is the case of F0187: "There is no time when you could recall
  anything that happened to you while you dreamlessly slept last night".
- **Locke's man (A0155)**: section 6 (F0184): "the identity of the same MAN consists; viz. in nothing but a
  participation of the same continued life, by constantly fleeting particles of matter, in succession
  vitally united to the same organized body". The two halves are `manReaches` and `manNoFurther`.
- **The prince (A0155)**: section 15 (F0184): "should the soul of a prince, carrying with it the consciousness
  of the prince's past life, enter and inform the body of a cobbler, as soon as deserted by his own
  soul, every one sees he would be the same PERSON with the prince, accountable only for the prince's
  actions: but who would say it was the same MAN?" The first clause is `carries`. `otherLife`, that he does
  not share the continued life of the prince's body, is RECONSTRUCTED: Locke speaks here of the body, which "goes to
  the making the man".
- **The lost memory (A0155)**: section 20 (F0184) states an objection: "Suppose I wholly lose the memory of some
  parts of my life, beyond a possibility of retrieving them [...] yet am I not the same person that did those
  actions, had those thoughts that I once was conscious of, though I have now forgot them?" This is `forgotten`;
  `sameLife` puts Locke's section 6 in place of the word "man", and is RECONSTRUCTED: section 20 says only that
  "I" is applied to "the MAN only", not that one continued life is shared. `presumption` is the view he finds
  behind the objection, "the same man being presumed to be the same person".

### Witnesses

- A0153: `SP1_facts_model` satisfies the premises of `SP1_general_is_boy`; `SP1_no_transitivity_model` those of
  `SP1_general_is_not_boy`. The models that keep Reid's step make "same person" transitive for all stages; the
  step is one case of that.
- A0154: `SP2_chain_model` satisfies the premises of the first three theorems; `SP2_night_model` those of
  `SP2_unrecalled_stage`, and there the one who wakes is the same person as the one of the evening before, and
  the sleeper is the same person as himself.
- A0155: `SP3_exchange_model` satisfies the premises of both VALID theorems: the one after the exchange is
  the same person as the prince, and the same man as the cobbler, whose actions he is not conscious of.

## What each row answers

**A0153.** *Question*: can Locke's criterion hold together with Reid's story? *Argument*: by the first half of
the criterion the general is the same person as the officer and the officer as the boy, so by Reid's step the
general is the same person as the boy; by the second half he is not. *Shows*: the six premises together are
contradictory, and any five of them are not. The three facts are consistent; so is the criterion with the facts,
if Reid's step fails; so are the criterion and the step with any two of the facts. *Open*: what each side makes
of it. Reid presents it as a consequence of Locke's doctrine, one that Locke "probably did not see": "a man may
be, and at the same time not be, the person that did a particular action". For one who holds with the
encyclopedia entry that identity is transitive, Reid's step is not open to choice; that is a reason from outside
the verdict, which itself points at no premise in particular.

**A0154.** *Question*: does the criterion survive if memories may be linked through intermediate stages?
*Argument*: the general remembers the officer, the officer remembered the boy, and that is a chain. *Shows*: the
general is the same person as the boy without Reid's step as a premise; transitivity now follows. The price is
stated by `SP2_direct_limit_fails`: the chain criterion no longer says that a person reaches back only as far
as direct consciousness does. Locke uses that limit for responsibility: what he "cannot recollect", he says,
"will no more belong to me, whether a part of me thought or did it, than if it had been thought or done by any
other immaterial being anywhere existing" (section 24); and of the Great Day, "it may be reasonable to think, no
one shall be made to answer for what he knows nothing of; but shall receive his doom, his conscience accusing or
excusing him" (section 22). With the chain the general is the person who was flogged, although he knows nothing
of it; whether he answers for it needs a premise about responsibility that this row does not have. *Open*: the
stages that no memory reaches. `SP2_unrecalled_stage` formalizes the objection of F0187: on the chain criterion
no one else is the same person as the dreamless sleeper, neither the one who fell asleep nor the one who wakes.
That the sleeper is the same person as himself is left standing. Locke accepts a like result for direct
consciousness: if Socrates waking and sleeping "do not partake of the same consciousness", they are "not the
same person" (section 19). Grice starts from states made of experiences and says that a series of them "may of
course contain gaps"; on that reading a dreamless sleep is a gap and not a stage, and the theorem does not
concern it.

**A0155.** *Question*: is the same human being always the same person? *Argument*: Locke ties "man" to one
continued life and "person" to consciousness, and describes cases where one goes on without the other. *Shows*:
on his two accounts the two come apart both ways: same person and not the same man (the prince), same man and not the
same person (the lost memory). In section 20 he uses this to answer the objection from lost memory: the word "I", he says, is there
applied to "the MAN only". The presumption that the same man is the same person cannot be added
to his accounts once a memory is lost. *Open*: whether his accounts of "man" and "person" are the right
ones; he grants that about the first "perhaps few are agreed" (section 21).

**Does A0155 answer A0153?** Locke died before Reid wrote, and his section 20 answers another objection: that
forgetting does not end a person. Applied by this page to the general, it says that he is the same man as the
boy and not the same person. That is one of Reid's two results; the other, that he is the same person, still
follows from `reaches` and Reid's step, because both concern persons only. The distinction alone does not remove
the contradiction.

## Butler's circle, in words

Butler 1736 (F0186), first dissertation, makes another objection: "one should really think it self-evident, that
consciousness of personal identity presupposes, and therefore cannot constitute, personal identity; any
more than knowledge, in any other case, can constitute truth, which it presupposes". It is not
about which stages are the same person but about what may explain what: if being conscious of an action as *mine* already
contains that I did it, consciousness cannot be what makes me the one who did it. He also denies the second half of
the criterion: "present consciousness of past actions or feelings is not necessary to our being the same persons who
performed those actions, or *once had* those feelings". The second claim is the denial of `noFurther`, one of the six
premises of A0153.

The first has no row and no verdict. "Presupposes" and "constitutes" are relations of explanation. In core Lean
one could write them as an order without loops, but then the whole objection would sit in
that definition. The theorems above are not affected by it in form: they use "conscious
of the actions of" as a relation given in advance, and a reader who holds with Butler that it cannot be given
in advance will not accept `reaches` as an explanation, even where it is true. Replies exist. Grice
grants that a definition by "consciousness of x as belonging to a self" is circular and puts memory in its
place; the encyclopedia entry reports another, "quasi-memory", which is like memory without the
requirement that the remembered experience be one's own. Reid has a related objection, that in Locke's doctrine "personal identity is confounded with the evidence
which we have of our personal identity".

## Existing rows that rest on a view of identity over time

In these rows of other domains a premise speaks of one individual at two times. Checked in the snippets;
nothing is changed there, and none of them uses a memory criterion. The rows are in the repository
[tollens-debates](https://github.com/marcodelpin/tollens-debates).

- Abortion: A0006, `N4_not_yet_human_as_biology`: "the individual is the same throughout (the sameness premise)", an
  organism early and late in its life; A0005, `E6b_the_life_of_this_organism_begins_at_conception`: one organism, "this organism", that
  exists at every time from fertilization on.
- End of life: A0119, in the premise it takes from Marquis (`M2`, "the one killed has a valuable
  future"): the future is that of the one killed, so the one who would live it is taken to be the same individual. The snippet
  does not state this as a premise; it is a reading of this page.

In Locke's terms the first two are about the same man or the same animal, one continued life, and not about the same
person. By A0155 a conclusion about the one does not pass to the other without a further premise.

## What core Lean cannot express faithfully

- **Consciousness and memory.** One predicate, "x is conscious of the actions of y", serves for Locke, Reid and
  Grice. Reid says that Locke uses the word differently from him: "It is impossible to understand the meaning of
  this, unless by consciousness be meant memory, the only faculty by which we have an immediate knowledge of our
  past actions". The story is told in Locke's word, so the predicate follows Locke's use as Reid reads it. It
  covers what x is conscious of and what x can become conscious of, without telling them apart. Grice's first
  version speaks of actual memories; with possible ones the chain is nearer to his next version. The theorems of
  A0154 hold on either reading, and so do the facts: a consciousness that cannot come back is not there either.
- **Persons, stages and actions.** Locke speaks of persons and of their actions; the rows speak of
  stages, and "conscious of y" stands for being conscious of the action in question done at stage y. A
  stage that recalls one action of y and not another is not distinguished.
- **Direction.** "Same person" is read from later to earlier and is not assumed to be symmetric. If it were, `noFurther`
  would ask the boy to be conscious of the general's actions.
- **Grice's final version.** After the version used here Grice replaces actual memory with the memory a state
  "would, given certain conditions, contain", and asks of every member that it would contain a memory of an
  experience in some previous member, or contains an experience of which some subsequent member would contain a
  memory. The series must also be "interlocking": "a series in which no subset of members is independent of all
  the rest", that is, some member of every subset is linked by such a memory, in one direction or the other, to
  a member outside it. A0154 is about the first version only.
- **Branching.** If one stage is remembered by two later ones that are two different people, the chain criterion
  makes each of them the same person as the first. The entry F0187 discusses this as "fission". It has no row here;
  read from later to earlier the relation gives no contradiction, and it does as soon as "same person" is also symmetric
  and transitive.
- **Which "man".** In section 21 Locke lists other meanings of "the same man", such as the same soul. A0155 uses the
  meaning of section 6 only.

## Sources

- F0184: Locke, An Essay concerning Human Understanding, book II, chapter xxvii (a chapter added in the
  second edition, 1694); quoted from https://www.gutenberg.org/ebooks/10615, whose capitals and spelling are kept; section numbers
  checked in the 1741 edition, https://archive.org/details/1741essayconcern01lockuoft, and in the 1905 one,
  https://archive.org/details/lockesessayconc00lockgoog
- F0185: Reid 1785, Essays on the Intellectual Powers of Man, essay III, chapter 6, pages 333-336; read in the first
  edition, https://archive.org/details/essaysonintellec00reiduoft (long s and capitals modernized here)
- F0186: Butler 1736, The Analogy of Religion, dissertation I, "Of Personal Identity"; read in Malcom's edition,
  https://www.gutenberg.org/ebooks/53346
- F0187: Olson, "Personal Identity", The Stanford Encyclopedia of Philosophy, revision of 2023, section 4 and the opening of 5,
  https://plato.stanford.edu/entries/identity-personal/
- F0188: Grice 1941, "Personal Identity", Mind 50 (200), from page 330; pages 340-346 read at
  https://archive.org/details/sim_mind_1941-10_50_200

## Checklist (Method guide v8, rule 5.3)

| rule | answer |
|---|---|
| 1.1, 4.11 | yes: the passages used are named and were read whole |
| 1.2 | n/a: units are cited by section or page of the author |
| 1.3, 1.5, 2.5, 4.5, 5.2 | n/a: published texts, no discussion |
| 1.4 | in part: no stake of the analyst was declared; formalization and text were written with AI assistance |
| 2.1 | yes: each position cites its source id |
| 2.2, 2.3 | yes: every premise tagged, every added one marked RECONSTRUCTED |
| 2.4 | yes: readings named under "What core Lean cannot express faithfully"; only one is formalized |
| 2.6 | n/a: no study is used |
| 2.7, 2.8 | n/a: the only facts are stipulated by the cases |
| 2.9, 2.10 | yes: search level 1; every source read in the original |
| 3.1, 3.2 | yes |
| 4.1, 4.2, 4.3, 4.4 | yes; the five fields are given per row |
| 4.6 | n/a: no count of a group is claimed |
| 4.7 | yes: between Locke and Reid the crux is whether consciousness makes someone the same person or, as Reid says, is "the evidence" of it; between Locke and Grice, direct or linked memory; both are claims about what a person is, argued, and may stay open |
| 4.8, 4.10 | n/a: plain Markdown page, no colour and no print layout |
| 4.9 | yes: mark `+` on the three verdicts with a reconstructed premise |
| 5.1 | human review: none yet; the authors cannot be asked, or were not |
| 5.3 | yes |

## How to verify

```
bash verify.sh                                  # all tables, the personal identity table among them
lean personal-identity/snippets/A0153.lean      # one row
lake build                                      # the whole library, Proofs/PersonalIdentity/Locke.lean included
```
