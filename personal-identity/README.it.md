[English](README.md) | **Italiano**

# Identità personale - la coscienza di Locke, il valoroso ufficiale di Reid e la catena dei ricordi

Stato dell'analisi: profondità 3: 3 righe (criteri soddisfatti singolarmente, su 3 righe: fonte per ogni premessa 3, obiezioni e repliche 3, taratura su un risultato pubblicato 0); revisione: verificata dalla macchina; revisione umana: nessuna per ora; revisione paritaria: nessuna; ampiezza: non ancora misurata.

Uno dei domini di Tollens (vedere `README.md` per il metodo e i tipi di verdetto). I percorsi qui
sotto sono relativi alla radice del repository. Lean: `Proofs/PersonalIdentity/Locke.lean`, un blocco per
riga (A0153-A0155); ogni riga ha uno snippet autonomo `personal-identity/snippets/<id>.lean` e un controllo
negativo `personal-identity/controls/<id>_control.lean`.

Solo core di Lean 4 (versione fissata in `lean-toolchain`). Guida al metodo v8. Livello di ricerca: 1 (ogni
fonte qui sotto è stata aperta). Il capitolo di Locke dalla sezione 6 in poi, il passo di Reid sull'ufficiale con
le repliche che lo seguono, la dissertazione di Butler e le pagine 340-346 di Grice sono stati letti per
intero; della voce di enciclopedia, la sezione 4 e l'inizio della 5.

Locke chiede che cosa renda qualcuno la stessa persona in due momenti, e risponde: non la stessa sostanza, né lo
stesso corpo vivente, ma la stessa coscienza. Reid replica con una storia in cui questa risposta dà due
risultati opposti su uno stesso generale. Le righe qui sotto separano la risposta di Locke, i fatti della storia
e il passaggio logico usato da Reid; poi l'emendamento che lascia sovrapporre i ricordi; poi la distinzione,
dello stesso Locke, tra la stessa persona e lo stesso uomo. Un verdetto dice che cosa segue da quali premesse;
non dice mai quale parte abbia ragione. Le traduzioni delle citazioni sono di questa pagina; i testi originali
sono nella pagina inglese.

## Come leggere questa pagina

- `SP1`, `SP2`, `SP3`: i teoremi di A0153, A0154 e A0155, nell'ordine della pagina. I numeri con la F sono
  fonti.
- "Stadio": una persona o un uomo vivente com'è in un certo momento (il ragazzo, l'ufficiale, il generale). "x è la
  stessa persona di y" si dice sempre di un x successivo e di un y precedente, o di uno stadio e di sé stesso.
- "Cosciente di": "x è cosciente delle azioni di y" (`Conscious x y`) abbrevia "x ne è, o può diventarne,
  cosciente", secondo il "CAN join itself" ("può congiungersi") di Locke (sezione 17).
- VALIDO significa "segue dalle premesse", non "vero". INCONSISTENTE significa che le tesi insieme implicano
  il falso; non dice quale vada abbandonata. CONSISTENTE significa che un modello le rende tutte vere
  insieme; non dice che siano vere.
- `[Locke's premise]`, `[Reid's premise]`, `[Grice's premise]` (premessa di Locke, di Reid, di Grice),
  `[definition]` (definizione): il sostenitore o il genere di una premessa, nei commenti degli snippet.
  `[fact, stipulated]`: un fatto assunto dalla storia, non affermato da questa pagina.
- RICOSTRUITA (RECONSTRUCTED nei commenti): aggiunta da questa pagina perché l'argomento segua; nessuna
  fonte la enuncia in quelle parole. Un verdetto che poggia su una premessa simile porta il segno `+`.
- Un testimone è un modello in cui tutte le premesse di un teorema VALIDO valgono insieme, così che il
  verdetto non poggi su premesse che si contraddicono.
- "Uomo" traduce la parola "man" di Locke: l'essere umano, la creatura vivente.

## Gli insiemi di premesse

| id | argomento | verdetto (Lean) | premessa che decide |
|----|-----------|-----------------|---------------------|
| A0153 | Reid 1785, saggio III, capitolo 6, obiezione al criterio di identità personale di Locke: l'ufficiale è cosciente delle frustate del ragazzo, il generale dell'impresa dell'ufficiale e non delle frustate | VALIDO: il generale è la stessa persona del ragazzo (`SP1_general_is_boy`); VALIDO: il generale non è la stessa persona del ragazzo (`SP1_general_is_not_boy`); INCONSISTENTE: il criterio di Locke nelle due direzioni, il passaggio di Reid e i tre fatti (`SP1_brave_officer`); CONSISTENTE: i tre fatti con la prima metà del criterio e la transitività (`SP1_facts_model`), e ogni insieme ottenuto togliendo una delle sei premesse (`SP1_facts_model`, `SP1_no_transitivity_model`, `SP1_no_reaches_model`, `SP1_two_facts_models`) | nessuna da sola: ciascuna delle sei è necessaria alla contraddizione, e il verdetto non sceglie tra esse |
| A0154 | Grice 1941, prima versione della sua analisi, poi emendata (il suo "preliminary shot", primo tentativo), come risposta all'obiezione di Reid: è la stessa persona chi è legato da una catena di ricordi sovrapposti, non soltanto da un ricordo diretto | VALIDO: il generale è la stessa persona del ragazzo, che ricordi o no le frustate (`SP2_general_is_boy_by_chain`); VALIDO: la transitività segue dal criterio della catena (`SP2_transitivity_follows`); VALIDO: con il criterio della catena e i fatti della storia, la tesi che si è la stessa persona soltanto fin dove arriva la coscienza diretta è falso (`SP2_direct_limit_fails`); VALIDO: nessun altro è la stessa persona di un dormiente che nessuno stadio ricorda (`SP2_unrecalled_stage`); CONSISTENTE: il criterio della catena con i tre fatti (`SP2_chain_model`) e con il sonno di una notte (`SP2_night_model`) | `chainReaches`, cioè che chi è legato da una catena di ricordi è la stessa persona; per il dormiente la sua conversa, `chainNoFurther` |
| A0155 | Locke, Essay II.xxvii.15 e 20, stessa persona e stesso uomo: il principe nel corpo del ciabattino, e la risposta di Locke all'obiezione del ricordo perduto | VALIDO: chi si sveglia nel corpo del ciabattino è la stessa persona del principe e non lo stesso uomo, segno `+` (`SP3_prince_in_cobbler`); VALIDO: chi ha perduto il ricordo di un'azione è lo stesso uomo e non la stessa persona di chi l'ha compiuta, segno `+` (`SP3_same_man_other_person`); INCONSISTENTE: la presunzione che lo stesso uomo sia la stessa persona, con le due spiegazioni di Locke e un ricordo perduto, segno `+` (`SP3_presumption`); CONSISTENTE: le due spiegazioni, nelle due direzioni, con lo scambio (`SP3_exchange_model`) | le due spiegazioni insieme: lo stesso uomo per la stessa vita continuata, la stessa persona per la stessa coscienza |

### Le premesse in parole e le loro fonti

I numeri di sezione del capitolo di Locke sono quelli delle edizioni del 1741 e del 1905; il testo del Project
Gutenberg, da cui sono prese le parole, divide in due la sezione 2 (le sue 2 e 3) e in due la sezione 8 (le sue
9 e 10): i suoi numeri sono maggiori di uno per le sezioni da 3 a 7 e di due dalla 9 in poi.

- **Il criterio di Locke (A0153, A0155)**: Locke, Essay II.xxvii (F0184). `reaches` è la sezione 16: qualunque
  cosa abbia la coscienza di azioni presenti e passate è la stessa persona cui entrambe appartengono. La sezione
  17 ha entrambe le metà: ciò con cui la coscienza di questa presente cosa pensante PUÒ congiungersi forma la
  stessa persona, ed è un solo sé con essa, e con nient'altro; il sé fa proprie le azioni di quella cosa "fin
  dove quella coscienza arriva, e non oltre". `noFurther` è anche la sezione 21: è impossibile far consistere
  l'identità personale in altro che nella coscienza, o farla arrivare più in là di quella. Le due metà sono
  insieme anche nella sezione 9: fin dove questa coscienza può essere estesa all'indietro a un'azione o a un
  pensiero passati, fin lì arriva l'identità di quella persona. Locke parla di ciò che la coscienza *può*
  raggiungere, qui e nella sezione 10 (fin dove un essere intelligente PUÒ ripetere l'idea di un'azione
  passata), perciò `Conscious` si legge "è, o può diventare, cosciente di".
- **I fatti in quella lettura (A0153-A0155)**: valgono ancora tutti. Chi è cosciente di un'azione può esserlo,
  quindi `officerRecalls`, `generalRecalls` e `carries` valgono. Il generale di Reid "aveva perduto del tutto la
  coscienza delle frustate": questa pagina legge "perduto del tutto" come "non può più diventarne cosciente",
  cioè `forgotten`; se potesse, la storia non sarebbe un caso contro Locke. Nella sezione 20 il ricordo è
  perduto senza possibilità di recuperarlo, e del sonno senza sogni F0187 dice che non c'è alcun momento in cui
  lo si possa ricordare. Che chi c'è dopo lo scambio non possa diventare cosciente delle azioni del ciabattino è
  posto da questa pagina, nel solo modello `SP3_exchange_model`.
- **Il passaggio di Reid (A0153)**: Reid 1785 (F0185) passa dai due passi a "il generale è la stessa persona di
  chi fu frustato a scuola" con le parole "se c'è qualche verità nella logica". Questo è `reidStep`, il singolo
  passaggio dal generale all'ufficiale al ragazzo; la legge generale, che "stessa persona" sia transitiva, non
  serve alla contraddizione. Reid non dice che Locke enunci il passaggio, e le sezioni del capitolo di Locke
  lette qui non lo enunciano. La voce di enciclopedia (F0187) non lo tratta come una premessa in più cui si
  possa rinunciare: l'identità è transitiva, la continuità della memoria no.
- **I tre fatti (A0153, A0154)**: Reid 1785 (F0185): quando prese lo stendardo era cosciente di essere stato
  frustato a scuola, e quando fu fatto generale era cosciente di avere preso lo stendardo, ma aveva perduto del
  tutto la coscienza delle frustate. Reid chiede soltanto che questo "si debba ammettere come possibile". Sono
  `officerRecalls`, `generalRecalls` e `forgotten`.
- **La catena (A0154)**: Grice 1941 (F0188), prima versione della sua analisi, il suo "preliminary shot": in una
  serie di stati temporanei totali appartenenti a una sola persona ogni membro contiene come elemento il ricordo
  di qualche esperienza che è un elemento del membro precedente; in una serie di stati che non appartengono a
  una sola persona questo non accade. Uno stato temporaneo totale è fatto di tutte le esperienze che una persona
  ha in un dato momento. Le due metà sono riformulate qui per gli stadi. La seconda dà `chainReaches`: se stadi
  che non sono di una sola persona non sono mai legati così, gli stadi legati così sono di una sola persona. La
  prima dà `chainNoFurther`: gli stadi di una sola persona sono legati così. Riguarda un membro e quello che lo
  precede, perciò `chainNoFurther` chiede una catena soltanto tra due stadi distinti: x è y stesso, oppure una
  catena riporta da x a y. Di questa versione Grice dice che "il paradosso sull'ufficiale non sorgerà", e poi la
  emenda (vedere "Che cosa Lean core non può esprimere fedelmente"). La voce di enciclopedia (F0187) riferisce
  la stessa mossa come un passaggio dai legami di memoria diretti a quelli indiretti, con una studentessa,
  un'avvocata e una donna anziana.
- **Il dormiente (A0154)**: `unrecalled` è il caso di F0187: non c'è alcun momento in cui si possa ricordare
  qualcosa di ciò che è accaduto la notte scorsa durante un sonno senza sogni.
- **L'uomo di Locke (A0155)**: sezione 6 (F0184): l'identità dello stesso UOMO consiste in nient'altro che nella
  partecipazione alla stessa vita continuata, da parte di particelle di materia sempre fuggevoli, unite
  vitalmente una dopo l'altra allo stesso corpo organizzato. Le due metà sono `manReaches` e `manNoFurther`.
- **Il principe (A0155)**: sezione 15 (F0184): se l'anima di un principe, portando con sé la coscienza della vita
  passata del principe, entrasse nel corpo di un ciabattino e lo informasse, appena abbandonato dalla
  propria anima, ognuno vede che sarebbe la stessa PERSONA del principe, responsabile soltanto delle azioni
  del principe; ma chi direbbe che è lo stesso UOMO? La prima clausola è `carries`. `otherLife`, cioè che non
  partecipi alla vita continuata del corpo del principe, è RICOSTRUITA: Locke parla qui del corpo, che
  concorre a fare l'uomo.
- **Il ricordo perduto (A0155)**: la sezione 20 (F0184) riporta un'obiezione: supponiamo che io perda del tutto
  il ricordo di alcune parti della mia vita, senza possibilità di recuperarle; non sono forse la stessa persona
  che compì quelle azioni ed ebbe quei pensieri di cui un tempo fui cosciente, benché ora li abbia dimenticati?
  Questo è `forgotten`; `sameLife` mette la sezione 6 di Locke al posto della parola "uomo", ed è RICOSTRUITA:
  la sezione 20 dice soltanto che "io" è applicato "soltanto all'UOMO", non che la vita continuata sia la
  stessa. `presumption` è l'idea che egli trova dietro l'obiezione, che lo stesso uomo sia presunto essere la
  stessa persona.

### Testimoni

- A0153: `SP1_facts_model` soddisfa le premesse di `SP1_general_is_boy`; `SP1_no_transitivity_model` quelle di
  `SP1_general_is_not_boy`. I modelli che conservano il passaggio di Reid rendono "stessa persona" transitiva
  per tutti gli stadi; il passaggio ne è un caso.
- A0154: `SP2_chain_model` soddisfa le premesse dei primi tre teoremi; `SP2_night_model` quelle di
  `SP2_unrecalled_stage`, e lì chi si sveglia è la stessa persona di chi c'era la sera prima, e il dormiente è
  la stessa persona di sé stesso.
- A0155: `SP3_exchange_model` soddisfa le premesse dei due teoremi VALIDI: chi c'è dopo lo scambio è la stessa
  persona del principe, e lo stesso uomo del ciabattino, delle cui azioni non è cosciente.

## Che cosa risponde ogni riga

**A0153.** *Domanda*: il criterio di Locke può valere insieme alla storia di Reid? *Argomento*: per la prima
metà del criterio il generale è la stessa persona dell'ufficiale e l'ufficiale del ragazzo, quindi per il
passaggio di Reid il generale è la stessa persona del ragazzo; per la seconda metà non lo è. *Mostra*: le sei
premesse insieme si contraddicono, e cinque qualsiasi di esse no. I tre fatti sono consistenti; lo è il criterio
con i fatti, se il passaggio di Reid non vale; lo sono il criterio e il passaggio con due qualsiasi dei fatti.
*Aperto*: che cosa ne fa ciascuna parte. Reid lo presenta come una conseguenza della dottrina di Locke, che
Locke "probabilmente non vide": un uomo può essere, e nello stesso tempo non essere, la persona che compì una
certa azione. Per chi ritiene, con la voce di enciclopedia, che l'identità sia transitiva, il passaggio di Reid
non è oggetto di scelta; è una ragione esterna al verdetto, che in sé non indica alcuna premessa in particolare.

**A0154.** *Domanda*: il criterio sopravvive se i ricordi possono essere legati attraverso stadi intermedi?
*Argomento*: il generale ricorda l'ufficiale, l'ufficiale ricordava il ragazzo, e questa è una catena. *Mostra*:
il generale è la stessa persona del ragazzo senza il passaggio di Reid come premessa; la transitività ora ne
segue. Il prezzo è enunciato da `SP2_direct_limit_fails`: il criterio della catena non dice più che una persona si
estende all'indietro soltanto fin dove arriva la coscienza diretta. Locke usa quel limite per la responsabilità:
ciò che non può richiamare alla mente, dice, non gli apparterrà più che se fosse stato pensato o compiuto da
qualunque altro essere immateriale (sezione 24); e del Gran Giorno, che può essere ragionevole pensare che
nessuno sarà chiamato a rispondere di ciò di cui non sa nulla, ma riceverà la sua sentenza, accusato o scusato
dalla propria coscienza (sezione 22). Con la catena il generale è la persona che fu frustata, benché non ne
sappia nulla; se ne risponda richiede una premessa sulla responsabilità che questa riga non ha. *Aperto*: gli
stadi che nessun ricordo raggiunge. `SP2_unrecalled_stage` formalizza l'obiezione di F0187: con il criterio
della catena nessun altro è la stessa persona del dormiente senza sogni, né chi si è addormentato né chi si
sveglia. Che il dormiente sia la stessa persona di sé stesso resta in piedi. Locke accetta un risultato simile
per la coscienza diretta: se Socrate sveglio e Socrate addormentato non partecipano della stessa coscienza, non
sono la stessa persona (sezione 19). Grice parte da stati fatti di esperienze e dice che una loro serie può
naturalmente contenere lacune; in quella lettura un sonno senza sogni è una lacuna e non uno stadio, e il
teorema non lo riguarda.

**A0155.** *Domanda*: lo stesso essere umano è sempre la stessa persona? *Argomento*: Locke lega "uomo" a una sola
vita continuata e "persona" alla coscienza, e descrive casi in cui l'una prosegue senza l'altra. *Mostra*: con le sue
due spiegazioni le due cose si separano nei due sensi: stessa persona e non lo stesso uomo (il principe), stesso uomo
e non la stessa persona (il ricordo perduto). Nella sezione 20 se ne serve per rispondere all'obiezione del ricordo
perduto: la parola "io", dice, vi è applicata "soltanto all'UOMO". La presunzione che lo stesso uomo sia la stessa
persona non può essere aggiunta alle sue spiegazioni una volta che un ricordo è perduto. *Aperto*: se le sue
spiegazioni di "uomo" e "persona" siano quelle giuste; egli concede che sulla prima "forse pochi sono d'accordo"
(sezione 21).

**A0155 risponde ad A0153?** Locke morì prima che Reid scrivesse, e la sua sezione 20 risponde a un'altra
obiezione: che dimenticare non ponga fine a una persona. Applicata da questa pagina al generale, dice che è lo
stesso uomo del ragazzo e non la stessa persona. È uno dei due risultati di Reid; l'altro, che sia la stessa
persona, segue ancora da `reaches` e dal passaggio di Reid, perché entrambi riguardano soltanto le persone. La
distinzione da sola non toglie la contraddizione.

## Il circolo di Butler, in parole

Butler 1736 (F0186), prima dissertazione, muove un'altra obiezione: si dovrebbe davvero ritenere evidente di per sé
che la coscienza dell'identità personale presuppone l'identità personale, e perciò non può costituirla, più di
quanto la conoscenza, in qualunque altro caso, possa costituire la verità che presuppone. Non riguarda quali stadi
siano la stessa persona, ma che cosa possa spiegare che cosa: se essere cosciente di un'azione come *mia* contiene già
che l'ho compiuta io, la coscienza non può essere ciò che mi rende chi l'ha compiuta. Butler nega anche la seconda metà del
criterio: la coscienza presente di azioni o sentimenti passati non è necessaria al nostro essere le stesse persone
che compirono quelle azioni, o ebbero un tempo quei sentimenti. Questa seconda tesi è la negazione di
`noFurther`, una delle sei premesse di A0153.

La prima non ha né riga né verdetto. "Presupporre" e "costituire" sono relazioni di spiegazione. In Lean core si
potrebbero scrivere come un ordine senza circoli, ma allora l'intera obiezione starebbe in quella definizione. I
teoremi qui sopra non ne sono toccati nella forma: usano "cosciente delle azioni di" come una relazione data in
anticipo, e chi ritiene con Butler che non possa essere data in anticipo non accetterà `reaches` come spiegazione,
nemmeno dove è vera. Esistono repliche. Grice concede che una definizione tramite la "coscienza di x come
appartenente a un sé" è circolare e mette al suo posto la memoria; la voce di enciclopedia ne riferisce un'altra, la
"quasi-memoria", che è come la memoria ma senza il requisito che l'esperienza ricordata sia la propria. Reid ha
un'obiezione affine: nella dottrina di Locke l'identità personale è confusa con la prova che ne abbiamo.

## Righe esistenti che poggiano su un'idea di identità nel tempo

In queste righe di altri domini una premessa parla di uno stesso individuo in due momenti. Verificato negli snippet;
nulla vi è cambiato, e nessuna di esse usa un criterio di memoria. Le righe sono nel repository
[tollens-debates](https://github.com/marcodelpin/tollens-debates).

- Aborto: A0006, `N4_not_yet_human_as_biology`: l'individuo è lo stesso per tutto il tempo (la "sameness premise"),
  un organismo all'inizio e più avanti nella sua vita; A0005, `E6b_the_life_of_this_organism_begins_at_conception`: un
  solo organismo, "questo organismo", che esiste in ogni momento dalla fecondazione in poi.
- Fine vita: A0119, nella premessa che prende da Marquis (`M2`, chi viene ucciso ha un futuro di valore): il
  futuro è quello di chi viene ucciso, perciò chi lo vivrebbe è inteso come lo stesso individuo. Lo snippet non lo enuncia
  come premessa; è una lettura di questa pagina.

Nei termini di Locke le prime due riguardano lo stesso uomo o lo stesso animale, una sola vita continuata, e non la
stessa persona. Per A0155 una conclusione sull'uno non passa all'altra senza una premessa ulteriore.

## Che cosa Lean core non può esprimere fedelmente

- **Coscienza e memoria.** Un solo predicato, "x è cosciente delle azioni di y", serve per Locke, Reid e Grice.
  Reid dice che Locke usa la parola diversamente da lui: è impossibile capire il senso di questo, a meno che per
  coscienza si intenda la memoria, la sola facoltà con cui abbiamo una conoscenza immediata delle nostre azioni
  passate. La storia è raccontata con la parola di Locke, perciò il predicato segue l'uso di Locke come lo legge
  Reid. Comprende ciò di cui x è cosciente e ciò di cui x può diventarlo, senza distinguerli. La prima versione
  di Grice parla di ricordi effettivi; con quelli possibili la catena è più vicina alla sua versione successiva.
  I teoremi di A0154 valgono in entrambe le letture, e così i fatti: una coscienza che non può tornare non c'è
  nemmeno ora.
- **Persone, stadi e azioni.** Locke parla di persone e delle loro azioni; le righe parlano di stadi, e "cosciente di
  y" sta per l'essere cosciente dell'azione in questione compiuta allo stadio y. Uno stadio che ricorda un'azione di y e
  non un'altra non è distinto.
- **La direzione.** "Stessa persona" si legge dal dopo al prima e non è assunta come simmetrica. Se lo fosse,
  `noFurther` chiederebbe al ragazzo di essere cosciente delle azioni del generale.
- **La versione finale di Grice.** Dopo la versione usata qui, Grice sostituisce al ricordo effettivo quello che
  uno stato conterrebbe date certe condizioni, e chiede a ogni membro di contenere, in quelle condizioni, il
  ricordo di un'esperienza di un membro precedente, oppure di contenere un'esperienza di cui un membro
  successivo conterrebbe il ricordo. La serie deve inoltre essere "interconnessa" ("interlocking"): una serie in
  cui nessun sottoinsieme di membri è indipendente da tutti gli altri, cioè qualche membro di ogni sottoinsieme
  è legato da un ricordo simile, in un senso o nell'altro, a un membro che ne sta fuori. A0154 riguarda soltanto
  la prima versione.
- **La ramificazione.** Se uno stadio è ricordato da due stadi successivi che sono due persone diverse, il criterio della
  catena fa di ciascuno la stessa persona del primo. La voce F0187 ne discute come "fissione". Qui non ha una riga;
  letta dal dopo al prima la relazione non dà contraddizione, e la dà non appena "stessa persona" è anche simmetrica
  e transitiva.
- **Quale "uomo".** Nella sezione 21 Locke elenca altri significati di "lo stesso uomo", come la stessa anima. A0155 usa
  soltanto quello della sezione 6.

## Fonti

- F0184: Locke, An Essay concerning Human Understanding, libro II, capitolo xxvii (capitolo aggiunto nella seconda
  edizione, 1694); citato da https://www.gutenberg.org/ebooks/10615; numeri di sezione controllati nell'edizione del 1741,
  https://archive.org/details/1741essayconcern01lockuoft, e in quella del 1905,
  https://archive.org/details/lockesessayconc00lockgoog
- F0185: Reid 1785, Essays on the Intellectual Powers of Man, saggio III, capitolo 6, pagine 333-336; letto nella prima
  edizione, https://archive.org/details/essaysonintellec00reiduoft
- F0186: Butler 1736, The Analogy of Religion, dissertazione I, "Of Personal Identity"; letto nell'edizione di Malcom,
  https://www.gutenberg.org/ebooks/53346
- F0187: Olson, "Personal Identity", The Stanford Encyclopedia of Philosophy, revisione del 2023, sezione 4 e inizio
  della 5, https://plato.stanford.edu/entries/identity-personal/
- F0188: Grice 1941, "Personal Identity", Mind 50 (200), da pagina 330; pagine 340-346 lette in
  https://archive.org/details/sim_mind_1941-10_50_200

## Lista di controllo (guida al metodo v8, regola 5.3)

| regola | risposta |
|---|---|
| 1.1, 4.11 | sì: i passi usati sono nominati e sono stati letti per intero |
| 1.2 | n/a: le unità sono citate per sezione o pagina dell'autore |
| 1.3, 1.5, 2.5, 4.5, 5.2 | n/a: testi pubblicati, nessuna discussione |
| 1.4 | in parte: nessun interesse dell'analista è stato dichiarato; formalizzazione e testo sono stati scritti con l'assistenza dell'IA |
| 2.1 | sì: ogni posizione cita l'id della sua fonte |
| 2.2, 2.3 | sì: ogni premessa ha un'etichetta, ogni premessa aggiunta è segnata RICOSTRUITA |
| 2.4 | sì: le letture sono nominate in "Che cosa Lean core non può esprimere fedelmente"; una sola è formalizzata |
| 2.6 | n/a: nessuno studio è usato |
| 2.7, 2.8 | n/a: i soli fatti sono assunti dai casi |
| 2.9, 2.10 | sì: livello di ricerca 1; ogni fonte letta nell'originale |
| 3.1, 3.2 | sì |
| 4.1, 4.2, 4.3, 4.4 | sì; i cinque campi sono dati per riga |
| 4.6 | n/a: non si afferma alcun conteggio su un gruppo |
| 4.7 | sì: tra Locke e Reid il punto di disaccordo è se la coscienza renda qualcuno la stessa persona o, come dice Reid, ne sia la prova; tra Locke e Grice, memoria diretta o per legami; sono tesi su che cosa sia una persona, si argomentano e possono restare aperte |
| 4.8, 4.10 | n/a: semplice pagina Markdown, senza colori né impaginazione per la stampa |
| 4.9 | sì: segno `+` sui tre verdetti con una premessa ricostruita |
| 5.1 | revisione umana: nessuna per ora; gli autori non possono essere interpellati, o non lo sono stati |
| 5.3 | sì |

## Come verificare

```
bash verify.sh                                  # tutte le tabelle, fra cui quella sull'identità personale
lean personal-identity/snippets/A0153.lean      # una riga
lake build                                      # l'intera libreria, Proofs/PersonalIdentity/Locke.lean compreso
```
