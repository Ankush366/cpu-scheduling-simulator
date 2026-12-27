
"use strict";
/* ================= Data ================= */
var COLORS = ["#6366f1","#0891b2","#d97706","#db2777","#16a34a","#7c3aed","#ea580c","#0d9488","#dc2626","#2563eb","#9333ea","#65a30d"];

var ALGOS = {
  fcfs:      { name:"FCFS",          tag:"First Come First Served", kind:"Non-preemptive",
    desc:"<b>First Come First Served.</b> Processes run in arrival order, like a queue at a ticket counter. Simple and fair, but one long job makes everyone behind it wait — the <b>convoy effect</b>." },
  sjf:       { name:"SJF",           tag:"Shortest Job First", kind:"Non-preemptive",
    desc:"<b>Shortest Job First.</b> Whenever the CPU is free, the waiting process with the smallest burst runs next. Gives the lowest average waiting time, but long jobs can starve." },
  srtf:      { name:"SRTF",          tag:"Shortest Remaining Time", kind:"Preemptive",
    desc:"<b>Shortest Remaining Time First</b> — preemptive SJF. Every time unit, the process closest to finishing runs; a new short job can interrupt a long one immediately." },
  rr:        { name:"Round Robin",   tag:"Time quantum turns", kind:"Preemptive",
    desc:"<b>Round Robin.</b> Each process gets a fixed <b>time quantum</b>, then goes to the back of the queue. Fair to everyone and great response time — the way real operating systems share the CPU." },
  priority:  { name:"Priority",      tag:"Highest priority first", kind:"Non-preemptive",
    desc:"<b>Priority (non-preemptive).</b> The highest-priority waiting process runs to completion. Lower number = higher priority here. Low-priority jobs may wait a long time." },
  priorityP: { name:"Priority P",    tag:"Preemptive priority", kind:"Preemptive",
    desc:"<b>Priority (preemptive).</b> A newly arrived higher-priority process immediately takes the CPU from the running one. Used where urgent work must never wait." }
};
var ALGO_KEYS = Object.keys(ALGOS);

var PRESETS = {
  "Classic textbook": [[0,8,3],[1,4,1],[2,9,4],[3,5,2]],
  "Convoy effect":    [[0,24,2],[0,3,1],[0,3,3]],
  "Busy arrivals":    [[0,5,2],[2,3,1],[4,8,3],[6,2,2],[8,4,1]],
  "Idle CPU gap":     [[0,3,1],[6,4,2],[12,2,1]]
};

var processes = [];   // {id, arrival, burst, priority}
var nextId = 1;
var algo = "fcfs";
var result = null;    // {segments, stats:{id:{...}}, makespan, busy}
var playTime = 0, playing = false, speed = 1, timer = null;

/* ================= Scheduling engine ================= */
function cloneProcs(list){
  return list.map(function(p){ return {id:p.id, arrival:p.arrival, burst:p.burst, priority:p.priority, remaining:p.burst}; });
}
function pushSeg(segs, id, start, end){
  if(end <= start) return;
  var last = segs[segs.length-1];
  if(last && last.id === id && last.end === start){ last.end = end; }
  else segs.push({id:id, start:start, end:end});
}
function byArrival(a,b){ return a.arrival - b.arrival || a.id - b.id; }

function simulate(list, algoKey, quantum){
  var ps = cloneProcs(list), segs = [], time = 0, done = 0;
  var firstStart = {}, finish = {};
  if(!ps.length) return {segments:[], stats:{}, makespan:0, busy:0};

  function runToCompletion(p){
    if(firstStart[p.id] === undefined) firstStart[p.id] = time;
    pushSeg(segs, p.id, time, time + p.remaining);
    time += p.remaining; p.remaining = 0; finish[p.id] = time; done++;
  }
  function idleUntil(t){ if(t > time){ pushSeg(segs, null, time, t); time = t; } }

  if(algoKey === "fcfs"){
    ps.slice().sort(byArrival).forEach(function(p){ idleUntil(p.arrival); runToCompletion(p); });
  }
  else if(algoKey === "sjf" || algoKey === "priority"){
    while(done < ps.length){
      var ready = ps.filter(function(p){ return p.remaining > 0 && p.arrival <= time; });
      if(!ready.length){ idleUntil(Math.min.apply(null, ps.filter(function(p){return p.remaining>0;}).map(function(p){return p.arrival;}))); continue; }
      ready.sort(algoKey === "sjf"
        ? function(a,b){ return a.burst - b.burst || byArrival(a,b); }
        : function(a,b){ return a.priority - b.priority || byArrival(a,b); });
      runToCompletion(ready[0]);
    }
  }
  else if(algoKey === "srtf" || algoKey === "priorityP"){
    while(done < ps.length){
      var r = ps.filter(function(p){ return p.remaining > 0 && p.arrival <= time; });
      if(!r.length){ idleUntil(Math.min.apply(null, ps.filter(function(p){return p.remaining>0;}).map(function(p){return p.arrival;}))); continue; }
      r.sort(algoKey === "srtf"
        ? function(a,b){ return a.remaining - b.remaining || byArrival(a,b); }
        : function(a,b){ return a.priority - b.priority || byArrival(a,b); });
      var p = r[0];
      if(firstStart[p.id] === undefined) firstStart[p.id] = time;
      pushSeg(segs, p.id, time, time + 1);
      p.remaining--; time++;
      if(p.remaining === 0){ finish[p.id] = time; done++; }
    }
  }
  else if(algoKey === "rr"){
    var sorted = ps.slice().sort(byArrival), idx = 0, queue = [];
    function enqueueArrived(){
      while(idx < sorted.length && sorted[idx].arrival <= time){ queue.push(sorted[idx]); idx++; }
    }
    while(done < ps.length){
      enqueueArrived();
      if(!queue.length){ idleUntil(sorted[idx].arrival); continue; }
      var cur = queue.shift();
      if(firstStart[cur.id] === undefined) firstStart[cur.id] = time;
      var slice = Math.min(quantum, cur.remaining);
      pushSeg(segs, cur.id, time, time + slice);
      cur.remaining -= slice; time += slice;
      enqueueArrived();                       // new arrivals join before the preempted process
      if(cur.remaining > 0) queue.push(cur);
      else { finish[cur.id] = time; done++; }
    }
  }

  var stats = {}, busy = 0;
  ps.forEach(function(p){
    var tat = finish[p.id] - p.arrival;
    stats[p.id] = { finish:finish[p.id], turnaround:tat, waiting:tat - p.burst,
                    response:firstStart[p.id] - p.arrival };
    busy += p.burst;
  });
  return { segments:segs, stats:stats, makespan:time, busy:busy };
}
function averages(res){
  var ids = Object.keys(res.stats), n = ids.length || 1;
  var sum = {waiting:0, turnaround:0, response:0};
  ids.forEach(function(id){ sum.waiting += res.stats[id].waiting; sum.turnaround += res.stats[id].turnaround; sum.response += res.stats[id].response; });
  return { waiting:sum.waiting/n, turnaround:sum.turnaround/n, response:sum.response/n };
}

/* ================= Helpers ================= */
function $(id){ return document.getElementById(id); }
function colorOf(id){ return COLORS[(id-1) % COLORS.length]; }
function fmt(n){ return (Math.round(n*100)/100).toString(); }
var toastTimer = null;
function toast(msg){
  var t = $("toast"); t.textContent = msg; t.classList.add("show");
  clearTimeout(toastTimer); toastTimer = setTimeout(function(){ t.classList.remove("show"); }, 2600);
}
function quantumVal(){ return Math.max(1, parseInt($("quantum").value,10) || 1); }

/* ================= Process editor ================= */
function renderProcesses(){
  var box = $("procList"); box.innerHTML = "";
  processes.forEach(function(p){
    var row = document.createElement("div"); row.className = "proc-row";
    row.innerHTML =
      '<span class="pid"><i style="background:'+colorOf(p.id)+'"></i>P'+p.id+'</span>' +
      '<input type="number" min="0" max="99" value="'+p.arrival+'" data-f="arrival" aria-label="P'+p.id+' arrival time">' +
      '<input type="number" min="1" max="99" value="'+p.burst+'" data-f="burst" aria-label="P'+p.id+' burst time">' +
      '<input type="number" min="1" max="99" value="'+p.priority+'" data-f="priority" aria-label="P'+p.id+' priority">' +
      '<button type="button" class="del" aria-label="Delete P'+p.id+'">✕</button>';
    row.querySelectorAll("input").forEach(function(inp){
      inp.addEventListener("input", function(){
        var v = parseInt(inp.value,10);
        if(isNaN(v)) return;
        var f = inp.getAttribute("data-f");
        p[f] = f === "arrival" ? Math.max(0,v) : Math.max(1,v);
        refresh(false);
      });
      inp.addEventListener("change", function(){ inp.value = p[inp.getAttribute("data-f")]; });
    });
    row.querySelector(".del").addEventListener("click", function(){
      if(processes.length <= 1){ toast("Keep at least one process"); return; }
      processes = processes.filter(function(x){ return x.id !== p.id; });
      renderProcesses(); refresh(true);
    });
    box.appendChild(row);
  });
  $("procCount").textContent = processes.length + (processes.length === 1 ? " process" : " processes");
}
function setProcesses(rows){
  processes = rows.map(function(r,i){ return {id:i+1, arrival:r[0], burst:r[1], priority:r[2]}; });
  nextId = processes.length + 1;
  renderProcesses(); refresh(true);
}

/* ================= Rendering the result ================= */
function refresh(resetPlay){
  result = simulate(processes, algo, quantumVal());
  if(resetPlay) playTime = 0;
  playTime = Math.min(playTime, result.makespan);
  renderStage(); renderCompare();
}
function renderStage(){
  var a = ALGOS[algo], avg = averages(result);
  $("stageTitle").textContent = a.name + " result";
  $("stageBadge").textContent = a.tag + " · " + a.kind + (algo === "rr" ? " · q=" + quantumVal() : "");
  $("clockMax").textContent = result.makespan;
  $("ganttSpan").textContent = "0 → " + result.makespan + " time units";

  /* Gantt */
  var g = $("gantt"); g.innerHTML = "";
  result.segments.forEach(function(s){
    var d = document.createElement("div");
    d.className = "seg" + (s.id === null ? " idle" : "");
    d.style.flex = (s.end - s.start) + " 1 0";
    if(s.id !== null) d.style.background = colorOf(s.id);
    d.title = (s.id === null ? "CPU idle" : "P" + s.id) + " · " + s.start + " → " + s.end;
    d.innerHTML = "<b>" + (s.id === null ? "idle" : "P" + s.id) + "</b><small>" + s.start + "–" + s.end + "</small>";
    g.appendChild(d);
  });
  var head = document.createElement("div"); head.className = "playhead"; head.id = "playhead";
  g.appendChild(head);

  /* Axis ticks at segment boundaries */
  var axis = $("axis"); axis.innerHTML = "";
  var ticks = {};
  result.segments.forEach(function(s){ ticks[s.start] = 1; ticks[s.end] = 1; });
  Object.keys(ticks).forEach(function(t){
    var sp = document.createElement("span");
    sp.textContent = t;
    sp.style.left = (result.makespan ? (t / result.makespan) * 100 : 0) + "%";
    axis.appendChild(sp);
  });

  /* Metrics */
  var util = result.makespan ? (result.busy / result.makespan) * 100 : 0;
  $("metrics").innerHTML =
    metric(fmt(avg.waiting), "units", "Avg waiting time") +
    metric(fmt(avg.turnaround), "units", "Avg turnaround") +
    metric(fmt(avg.response), "units", "Avg response time") +
    metric(fmt(util), "%", "CPU utilization");

  /* Table */
  var body = $("resultBody"); body.innerHTML = "";
  processes.slice().sort(function(x,y){ return x.id - y.id; }).forEach(function(p){
    var s = result.stats[p.id];
    var tr = document.createElement("tr");
    tr.innerHTML = '<td><span class="pid"><i style="background:'+colorOf(p.id)+'"></i>P'+p.id+'</span></td>' +
      "<td>"+p.arrival+"</td><td>"+p.burst+"</td><td>"+s.finish+"</td>" +
      "<td>"+s.turnaround+"</td><td><b>"+s.waiting+"</b></td><td>"+s.response+"</td>";
    body.appendChild(tr);
  });
  var trAvg = document.createElement("tr"); trAvg.className = "avg";
  trAvg.innerHTML = "<td>Average</td><td>—</td><td>—</td><td>—</td><td>"+fmt(avg.turnaround)+
    "</td><td>"+fmt(avg.waiting)+"</td><td>"+fmt(avg.response)+"</td>";
  body.appendChild(trAvg);

  var scrub = $("scrub"); scrub.max = result.makespan; scrub.value = playTime;
  updatePlaybackUI();
}
function metric(v, unit, k){
  return '<div class="metric"><div class="v">'+v+' <small>'+unit+'</small></div><div class="k">'+k+'</div></div>';
}

/* ================= Playback ================= */
function stateAt(t){
  var running = null, executed = {};
  result.segments.forEach(function(s){
    var overlap = Math.max(0, Math.min(s.end, t) - s.start);
    if(s.id !== null && overlap > 0) executed[s.id] = (executed[s.id] || 0) + overlap;
    if(t >= s.start && t < s.end) running = s.id;
  });
  if(t >= result.makespan) running = null;
  var ready = [], finished = [];
  processes.forEach(function(p){
    var left = p.burst - (executed[p.id] || 0);
    if(left <= 0) finished.push(p);
    else if(p.arrival <= t && p.id !== running) ready.push({p:p, left:left});
  });
  var runLeft = null;
  if(running !== null){
    var rp = processes.filter(function(p){ return p.id === running; })[0];
    runLeft = rp.burst - (executed[running] || 0);
  }
  return { running:running, ready:ready, finished:finished, runLeft:runLeft };
}
function updatePlaybackUI(){
  $("clock").textContent = playTime;
  $("scrub").value = playTime;
  var head = $("playhead");
  if(head) head.style.left = (result.makespan ? (playTime / result.makespan) * 100 : 0) + "%";

  var segs = $("gantt").querySelectorAll(".seg");
  result.segments.forEach(function(s,i){
    if(!segs[i]) return;
    segs[i].classList.toggle("active", playTime >= s.start && playTime < s.end);
    segs[i].classList.toggle("dim", s.end <= playTime);
  });

  var st = stateAt(playTime);
  var now = $("cpuNow"), rem = $("cpuRem"), card = $("cpuCard");
  if(playTime >= result.makespan){
    now.textContent = "Done ✓"; now.style.color = "var(--good)";
    rem.textContent = "all processes finished"; card.style.borderColor = "var(--good)";
  } else if(st.running !== null){
    now.textContent = "P" + st.running; now.style.color = colorOf(st.running);
    rem.textContent = st.runLeft + " unit" + (st.runLeft === 1 ? "" : "s") + " remaining";
    card.style.borderColor = colorOf(st.running);
  } else {
    now.textContent = "Idle"; now.style.color = "var(--muted)";
    rem.textContent = "waiting for next arrival"; card.style.borderColor = "var(--line)";
  }

  var q = $("queueChips"); q.innerHTML = "";
  if(!st.ready.length && !st.finished.length){
    q.innerHTML = '<span class="empty">Queue is empty</span>';
  }
  st.ready.forEach(function(r){
    var c = document.createElement("span"); c.className = "qchip";
    c.style.background = colorOf(r.p.id);
    c.textContent = "P" + r.p.id + " · " + r.left + " left";
    q.appendChild(c);
  });
  st.finished.forEach(function(p){
    var c = document.createElement("span"); c.className = "qchip done";
    c.style.background = colorOf(p.id);
    c.textContent = "P" + p.id + " ✓";
    q.appendChild(c);
  });
  if(!st.ready.length && st.finished.length && playTime < result.makespan){
    var e = document.createElement("span"); e.className = "empty"; e.textContent = "nobody waiting";
    q.insertBefore(e, q.firstChild);
  }
}
function setPlaying(on){
  playing = on;
  $("playBtn").innerHTML = on ? "❚❚ Pause" : "▶ Play";
  clearInterval(timer);
  if(on){
    if(playTime >= result.makespan) playTime = 0;
    timer = setInterval(function(){
      playTime++;
      if(playTime >= result.makespan){ playTime = result.makespan; setPlaying(false); }
      updatePlaybackUI();
    }, 650 / speed);
    updatePlaybackUI();
  }
}

/* ================= Compare ================= */
function renderCompare(){
  var rows = ALGO_KEYS.map(function(k){
    var r = simulate(processes, k, quantumVal());
    return { key:k, avg:averages(r), util: r.makespan ? r.busy/r.makespan*100 : 0 };
  });
  var best = Math.min.apply(null, rows.map(function(r){ return r.avg.waiting; }));
  var max = Math.max.apply(null, rows.map(function(r){ return r.avg.waiting; })) || 1;
  $("compareNote").textContent = "Round Robin here uses quantum q=" + quantumVal() + " (select Round Robin above to change it).";
  var box = $("compareList"); box.innerHTML = "";
  rows.slice().sort(function(a,b){ return a.avg.waiting - b.avg.waiting; }).forEach(function(r){
    var d = document.createElement("div"); d.className = "cmp-row";
    d.innerHTML =
      '<div class="cmp-name">' + ALGOS[r.key].name +
        (r.avg.waiting === best ? ' <span class="best">Best waiting</span>' : '') + '</div>' +
      '<div class="bar-track"><div class="bar" style="width:' + Math.max(3, r.avg.waiting/max*100) + '%"></div></div>' +
      '<div class="cmp-nums">' + fmt(r.avg.waiting) + ' wait<small>' + fmt(r.avg.turnaround) + ' turnaround</small></div>';
    box.appendChild(d);
  });
}

/* ================= Exports ================= */
function download(name, content, type){
  var blob = new Blob([content], {type:type});
  var a = document.createElement("a");
  a.href = URL.createObjectURL(blob); a.download = name;
  document.body.appendChild(a); a.click(); a.remove();
  setTimeout(function(){ URL.revokeObjectURL(a.href); }, 2000);
}
function summaryText(){
  var avg = averages(result);
  var lines = ["CPU Scheduling — " + ALGOS[algo].name + (algo === "rr" ? " (quantum " + quantumVal() + ")" : ""),
    "Gantt: " + result.segments.map(function(s){ return (s.id === null ? "idle" : "P"+s.id) + " ["+s.start+"-"+s.end+"]"; }).join(" → ")];
  processes.slice().sort(function(a,b){return a.id-b.id;}).forEach(function(p){
    var s = result.stats[p.id];
    lines.push("P"+p.id+": arrival "+p.arrival+", burst "+p.burst+", finish "+s.finish+
      ", turnaround "+s.turnaround+", waiting "+s.waiting+", response "+s.response);
  });
  lines.push("Average waiting " + fmt(avg.waiting) + " · Average turnaround " + fmt(avg.turnaround) +
    " · Average response " + fmt(avg.response));
  return lines.join("\n");
}

/* ================= Wire up ================= */
function buildPicker(){
  var box = $("algoPicker");
  ALGO_KEYS.forEach(function(k){
    var b = document.createElement("button");
    b.type = "button"; b.className = "algo"; b.setAttribute("aria-pressed", k === algo ? "true" : "false");
    b.innerHTML = "<b>" + ALGOS[k].name + "</b><span>" + ALGOS[k].tag + " · " + ALGOS[k].kind + "</span>";
    b.addEventListener("click", function(){
      algo = k;
      box.querySelectorAll(".algo").forEach(function(x){ x.setAttribute("aria-pressed","false"); });
      b.setAttribute("aria-pressed","true");
      $("algoDesc").innerHTML = ALGOS[k].desc;
      $("quantumBox").classList.toggle("show", k === "rr");
      setPlaying(false); refresh(true);
    });
    box.appendChild(b);
  });
  $("algoDesc").innerHTML = ALGOS[algo].desc;

  var presets = $("presets");
  Object.keys(PRESETS).forEach(function(name){
    var c = document.createElement("button");
    c.type = "button"; c.className = "chip"; c.textContent = name;
    c.addEventListener("click", function(){ setPlaying(false); setProcesses(PRESETS[name]); toast("Loaded: " + name); });
    presets.appendChild(c);
  });

  var learn = $("learnList");
  ALGO_KEYS.forEach(function(k){
    var d = document.createElement("details");
    d.innerHTML = "<summary>" + ALGOS[k].name + " — " + ALGOS[k].tag + "</summary>" +
      '<div class="body">' + ALGOS[k].desc + "</div>";
    learn.appendChild(d);
  });
}

$("quantum").addEventListener("input", function(){ refresh(false); });
$("addProc").addEventListener("click", function(){
  if(processes.length >= 12){ toast("Maximum 12 processes"); return; }
  processes.push({id:nextId++, arrival:0, burst:4, priority:2});
  renderProcesses(); refresh(true);
});
$("randomProc").addEventListener("click", function(){
  var n = 4 + Math.floor(Math.random()*3), rows = [];
  for(var i=0;i<n;i++) rows.push([Math.floor(Math.random()*7), 1+Math.floor(Math.random()*10), 1+Math.floor(Math.random()*4)]);
  setPlaying(false); setProcesses(rows); toast("Random process set generated");
});
function runAndPlay(){
  setPlaying(false); refresh(true);
  document.querySelector(".stage-head").scrollIntoView({behavior:"smooth", block:"center"});
  setTimeout(function(){ setPlaying(true); }, 350);
}
$("runBtn").addEventListener("click", runAndPlay);
$("heroRun").addEventListener("click", runAndPlay);
$("playBtn").addEventListener("click", function(){ setPlaying(!playing); });
$("restartBtn").addEventListener("click", function(){ setPlaying(false); playTime = 0; updatePlaybackUI(); });
$("stepBack").addEventListener("click", function(){ setPlaying(false); playTime = Math.max(0, playTime-1); updatePlaybackUI(); });
$("stepFwd").addEventListener("click", function(){ setPlaying(false); playTime = Math.min(result.makespan, playTime+1); updatePlaybackUI(); });
$("scrub").addEventListener("input", function(){ setPlaying(false); playTime = parseInt(this.value,10) || 0; updatePlaybackUI(); });
$("speedBox").querySelectorAll("button").forEach(function(b){
  b.addEventListener("click", function(){
    speed = parseFloat(b.getAttribute("data-speed"));
    $("speedBox").querySelectorAll("button").forEach(function(x){ x.setAttribute("aria-pressed","false"); });
    b.setAttribute("aria-pressed","true");
    if(playing) setPlaying(true);
  });
});
$("csvBtn").addEventListener("click", function(){
  var rows = [["Process","Arrival","Burst","Priority","Finish","Turnaround","Waiting","Response"]];
  processes.slice().sort(function(a,b){return a.id-b.id;}).forEach(function(p){
    var s = result.stats[p.id];
    rows.push(["P"+p.id,p.arrival,p.burst,p.priority,s.finish,s.turnaround,s.waiting,s.response]);
  });
  download("cpu-scheduling-" + algo + ".csv", rows.map(function(r){ return r.join(","); }).join("\n"), "text/csv");
  toast("CSV downloaded");
});
$("copyBtn").addEventListener("click", function(){
  var text = summaryText();
  if(navigator.clipboard && navigator.clipboard.writeText){
    navigator.clipboard.writeText(text).then(function(){ toast("Summary copied — paste it anywhere"); },
      function(){ toast("Copy blocked by the browser"); });
  } else toast("Copy not available here — use Export CSV");
});
$("htmlBtn").addEventListener("click", function(){
  download("index.html", "<!doctype html>\n" + document.documentElement.outerHTML, "text/html");
  toast("index.html downloaded — push it to GitHub");
});

/* ================= Start ================= */
buildPicker();
setProcesses(PRESETS["Classic textbook"]);
